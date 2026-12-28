use super::*;
use ir_core::ast::Bits;
use serde_json::Value;
use std::fmt::Write as _;

type Test = Result<(), Box<dyn std::error::Error>>;

#[test]
fn four_latches_keep_five_distinct_backedges_and_their_effects() -> Test {
    let source = "fn @rotate(%x: bv32, %y: bv32, %z: bv32, %first: bv1, %second: bv1, %third: bv1, %again: bv1) -> bv32 {
        entry: jump head(%x, %y, %z)
        head(%a: bv32, %b: bv32, %c: bv32): br_if %first, one, pick
        one: device_write[1, bv32] %a
            jump head(%c, %a, %b)
        pick: br_if %second, two, last
        two: device_write[2, bv32] %b
            jump head(%b, %c, %a)
        last: br_if %third, three, four
        three: device_write[3, bv32] %c
            br_if %again, head(%a, %c, %b), head(%b, %a, %c)
        four: device_write[4, bv32] %a
            br_if %again, head(%c, %b, %a), done(%b)
        done(%out: bv32): ret %out
    }";
    let f = fixture(source, PseudoOptions::default())?;
    DecompVerifier::verify(&f)?;
    let text = f.render();
    assert_eq!(text.matches("loop {").count(), 1, "{text}");
    assert_eq!(text.matches("continue bb1(").count(), 2, "{text}");
    assert_eq!(text.matches("bind bb1(").count(), 1, "{text}");
    assert_eq!(text.lines().filter(|line| line.contains("continue bb1(") && line.contains("parallel")).count(), 2, "{text}");
    for port in 1..=4 {
        assert_eq!(
            text.matches(&format!("device_write[{port},")).count(),
            1,
            "{text}"
        );
    }
    let loops: Vec<_> = f
        .walk()
        .filter_map(|(id, node)| {
            let NodeKind::Loop { header, latches } = &node.kind else {
                return None;
            };
            Some((id, *header, latches))
        })
        .collect();
    let [(region, header, latches)] = loops.as_slice() else {
        panic!("expected one natural-loop union");
    };
    assert_eq!(*header, BlockId(1));
    assert_eq!(**latches, [BlockId(2), BlockId(4), BlockId(6), BlockId(7)]);
    for &latch in *latches {
        assert_eq!(
            f.nodes[f.block(latch).ok_or("latch")?.0].parent,
            Some(*region)
        );
        assert_eq!(
            f.provenance.disposition(Site::Inst(latch, 0)),
            Some(PlanDisposition::Printed)
        );
    }
    let header_zoom = f.zoom([*header])?;
    let cut = header_zoom.omitted().ok_or("missing cuts")?;
    let params = &f.body().function().blocks[1].params;
    let backs: Vec<_> = cut
        .boundary
        .iter()
        .filter(|e| e.edge.target == *header && e.from != BlockId(0))
        .collect();
    let expected = [
        (2, 0, [2, 0, 1]),
        (4, 0, [1, 2, 0]),
        (6, 0, [0, 2, 1]),
        (6, 1, [1, 0, 2]),
        (7, 0, [2, 1, 0]),
    ];
    assert_eq!(backs.len(), expected.len());
    for (back, (from, ordinal, permutation)) in backs.into_iter().zip(expected) {
        assert_eq!((back.from.0, back.ordinal), (from, ordinal));
        assert_eq!(back.edge.bindings.len(), 3);
        for (i, &source) in permutation.iter().enumerate() {
            let binding = back.edge.bindings[i];
            assert_eq!(binding.parameter, params[i].id);
            assert_eq!(
                f.expressions[binding.argument.0].value(),
                Some(params[source].id)
            );
        }
    }
    Ok(())
}

// Irreducible blocks occur in *listing* order between the candidate for a
// fallthrough and its actual successor. Both labels are external entries.
const SCC: &str = "left: device_write[31, bv32] 1:bv32
    br_if %l, right, exit
right: device_write[32, bv32] 2:bv32
    br_if %r, left, exit";

fn assert_scc_cut(prefix: &str, suffix: &str, left: u32) -> Test {
    let source = |first: &str, second: &str| {
        format!(
            "fn @cross(%test: bv1, %pick: bv1, %l: bv1, %r: bv1) -> () {{
        {prefix}
        {first}
        {second}
        exit: ret
    }}"
        )
    };
    let f = fixture(&source(SCC, suffix), PseudoOptions::default())?;
    DecompVerifier::verify(&f)?;
    let text = f.render();
    // Same CFG, but place the two SCC members after the continuation. This
    // distinguishes a blocked fallthrough from a layout that never folds.
    let control = fixture(&source(suffix, SCC), PseudoOptions::default())?.render();
    assert!(
        !control.contains(&format!("goto bb{left};")),
        "missed legal fallthrough: {control}"
    );
    let right = left + 1;
    let next = right + 1;
    let (before, tail) = text
        .split_once(&format!("bb{left}:"))
        .ok_or_else(|| format!("no entry label: {text}"))?;
    assert!(
        before.contains(&format!("goto bb{next};")),
        "fell through into the wrong SCC entry: {text}"
    );
    let (region, _) = tail
        .split_once(&format!("bb{next}:"))
        .ok_or_else(|| format!("no successor after SCC: {text}"))?;
    assert!(region.contains(&format!("bb{right}:")), "{text}");
    for port in [31, 32] {
        let write = format!("device_write[{port},");
        assert!(region.contains(&write), "{text}");
        assert_eq!(text.matches(&write).count(), 1, "{text}");
    }
    let entries = [BlockId(left), BlockId(right)];
    assert!(f.nodes().iter().any(
        |node| matches!(&node.kind, NodeKind::Labels {entries: blocks} if *blocks == entries)
    ));
    let entries_zoom = f.zoom(entries)?;
    let cut = entries_zoom
        .omitted()
        .ok_or("missing entry and exit cuts")?;
    for entry in entries {
        assert_eq!(
            cut.boundary
                .iter()
                .filter(|e| e.edge.target == entry)
                .count(),
            1
        );
        assert_eq!(cut.boundary.iter().filter(|e| e.from == entry).count(), 1);
    }
    Ok(())
}

#[test]
fn early_return_cannot_fall_through_a_reserved_scc() -> Test {
    assert_scc_cut(
        "entry: br_if %test, early, cont\nearly: ret",
        "cont: br_if %pick, left, right",
        2,
    )
}

#[test]
fn diamond_cannot_fall_through_a_reserved_scc() -> Test {
    assert_scc_cut(
        "entry: br_if %test, yes, no
        yes: barrier[1]
            jump cont
        no: barrier[2]
            jump cont",
        "cont: br_if %pick, left, right",
        3,
    )
}

#[test]
fn preheader_cannot_absorb_a_loop_beyond_a_reserved_scc() -> Test {
    assert_scc_cut(
        "entry: jump head",
        "head: br_if %test, body, cont
        body: barrier[1]
            jump head
        cont: br_if %pick, left, right",
        1,
    )
}

#[test]
fn loop_exit_cannot_fall_through_a_reserved_scc() -> Test {
    assert_scc_cut(
        "entry: jump head
        head: br_if %test, body, cont
        body: barrier[1]
            jump head",
        "cont: br_if %pick, left, right",
        3,
    )
}

#[test]
fn unreachable_components_are_rejected_before_projection() {
    let source = "fn @unreachable() -> () { entry: ret\nisland: barrier[1]\nret }";
    assert!(
        fixture(source, PseudoOptions::default())
            .is_err_and(|e| e.to_string().contains("unreachable block bb1"))
    );
}

#[test]
fn sparse_and_disconnected_zooms_keep_duplicate_edge_ordinals_after_one_analysis() -> Test {
    let mut source = String::from("fn @long(%take: bv1) -> () { entry: jump p1(1:bv32, 2:bv32)\n");
    for i in 1..400 {
        let next = i + 1;
        write!(source, "p{i}(%a{i}: bv32, %b{i}: bv32): ")?;
        if i == 200 {
            writeln!(
                source,
                "br_if %take, p201(%b200, %a200), p201(%a200, %b200)"
            )?;
        } else if i == 250 {
            // Every block of the *function* is reachable. The projection
            // disconnects this second exit by cutting its only incoming edge.
            writeln!(source, "br_if %take, p251(%a250, %b250), disconnected")?;
        } else {
            writeln!(source, "jump p{next}(%a{i}, %b{i})")?;
        }
    }
    source.push_str(
        "p400(%a400: bv32, %b400: bv32): device_write[1, bv32] %a400
        device_write[2, bv32] %b400
        ret
        disconnected: barrier[3]
        ret }",
    );
    ANALYSIS_RUNS.with(|counter| counter.set(0));
    let f = fixture(&source, PseudoOptions::default())?;
    assert_eq!(f.blocks.len(), 402);
    let owner = f.body();
    let at = |i| Address {
        pc: ENTRY.pc + i,
        ..ENTRY
    };
    let selected = [BlockId(0), BlockId(200), BlockId(400), BlockId(401)];
    let sparse = f.zoom(selected)?;
    let summary = sparse.omitted().ok_or("missing sparse boundary")?;
    assert_eq!((summary.blocks, summary.sites), (398, 398));
    assert!(!sparse.entry_omitted());
    assert_eq!(sparse.external_defs().len(), 4);
    let cuts: Vec<_> = summary
        .boundary
        .iter()
        .map(|b| (b.from.0, b.ordinal, b.edge.target.0))
        .collect();
    assert_eq!(
        cuts,
        [
            (0, 0, 1),
            (199, 0, 200),
            (200, 0, 201),
            (200, 1, 201),
            (250, 1, 401),
            (399, 0, 400)
        ]
    );
    let doc = sparse.to_json()?;
    for _ in 0..3 {
        let join = f.zoom_at(at(201), 0)?;
        assert_eq!(join.external_defs().len(), 2);
        let cuts = &join.omitted().ok_or("missing parallel edges")?.boundary;
        assert_eq!(cuts.len(), 3);
        assert_eq!((cuts[0].from, cuts[0].ordinal), (BlockId(200), 0));
        assert_eq!((cuts[1].from, cuts[1].ordinal), (BlockId(200), 1));
        assert_eq!(
            cuts[0].edge.bindings[0].argument,
            cuts[1].edge.bindings[1].argument
        );
        assert_ne!(
            cuts[0].edge.bindings[0].argument,
            cuts[1].edge.bindings[0].argument
        );
        let exit = f.zoom_at(at(400), 1)?;
        assert!(exit.entry_omitted());
        assert_eq!(exit.blocks(), [f.blocks[399], f.blocks[400]]);
        assert_eq!(exit.external_defs().len(), 2);
        let island = f.zoom_at(at(401), 0)?;
        assert_eq!(island.blocks(), [f.blocks[401]]);
        assert!(island.entry_omitted() && island.external_defs().is_empty());
        let incoming = &island.omitted().ok_or("missing mainland")?.boundary;
        let [cut] = incoming.as_slice() else {
            panic!("expected exactly one cut")
        };
        assert_eq!(
            (cut.from, cut.ordinal, cut.edge.target),
            (BlockId(250), 1, BlockId(401))
        );
        let mainland = f.zoom((0..401).map(BlockId))?;
        let rest = mainland.omitted().ok_or("missing disconnected block")?;
        assert_eq!((rest.blocks, rest.sites), (1, 2));
        assert_eq!(rest.boundary.len(), 1);
        assert!(std::ptr::eq(rest.boundary[0].edge, cut.edge));
        assert_eq!(
            f.zoom(selected.into_iter().rev().chain(selected))?
                .to_json()?,
            doc
        );
        assert!(std::ptr::eq(owner, f.body()));
    }
    assert!(f.zoom_at(ENTRY, usize::MAX)?.omitted().is_none());
    assert_eq!(ANALYSIS_RUNS.with(|counter| counter.get()), 1);
    Ok(())
}

const EVIDENCE: &str = "fn @evidence(%x: bv32, %c: bv1) -> bv32 {
    entry: %z: bv32 = xor %x, %x
        br_if %c, use(%z), other
    use(%y: bv32): ret %y
    other: ret 7:bv32
}";

#[test]
fn an_unrelated_live_edit_does_not_pin_a_stale_overlay_name() -> Test {
    struct Overlay(&'static str);
    impl PresentationOverlay for Overlay {
        fn function_name(&self, _: Address) -> Option<&str> {
            Some(self.0)
        }
    }
    let project = |name| {
        fixture_with_overlay(
            EVIDENCE,
            PseudoOptions::default(),
            FrameContract::StrictFlatMemory,
            Some(&Overlay(name)),
        )
    };
    let mut f = project("old_symbol")?;
    f.set_comment(Some("user note".into()));
    assert_eq!(
        f.refresh(project("from_index")?).invalidate,
        Invalidation::Layout
    );
    assert_eq!(f.name(), "from_index");
    assert_eq!(f.comment(), Some("user note"));
    assert!(f.render().contains("fn from_index("));
    f.rename("user_name")?;
    f.set_comment(None);
    f.refresh(project("third_name")?);
    assert_eq!(f.name(), "user_name");
    assert!(f.comment().is_none());
    Ok(())
}

#[test]
fn overlay_and_proof_refresh_invalidate_only_their_own_scope() -> Test {
    let mut f = fixture(EVIDENCE, PseudoOptions::default())?;
    let subject = f.subject.clone();
    let term = |b| {
        f.provenance
            .statement(Site::Term(BlockId(b)))
            .expect("term")
    };
    let (entry, used, unrelated) = (term(0), term(1), term(2));
    let expr = ExprId(0);
    let layout = f.rename_expression(expr, "input")?;
    assert_eq!(layout.invalidate, Invalidation::Layout);
    assert!(!layout.nodes.contains(&unrelated));
    f.set_node_comment(entry, Some("origin".into()))?;
    let note = ProofAnnotation {
        subject: subject.clone(),
        authority: ProofAuthority::default(),
        note: "display only".into(),
    };
    f.annotate_proof(note.clone())?;
    let fresh = fixture(EVIDENCE, PseudoOptions::default())?;
    assert_eq!(f.refresh(fresh).invalidate, Invalidation::Layout);
    assert_eq!(f.node_comment(entry), Some("origin"));
    let hint = DisplayHint::Field("payload".into());
    let recovery = f.set_display_hint(expr, Some(hint.clone()))?;
    assert_eq!(recovery.invalidate, Invalidation::Recovery);
    assert!(recovery.nodes.contains(&entry) && recovery.nodes.contains(&used));
    assert!(!recovery.nodes.contains(&unrelated));
    assert_eq!(f.subject(), &subject);
    let value = f.body().function().blocks[0].insts[0].results[0].id;
    let facts = FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(subject.body_id),
        authority: ProofAuthority::sat_smt(
            None,
            ProofCompleteness::Complete,
            vec!["checked inputs".into()],
        ),
        constants: [(value, Bits::from_u64(Width::B32, 0))].into(),
        ..Default::default()
    };
    let table = [(ENTRY, facts)].into();
    let checked = fixture(
        EVIDENCE,
        PseudoOptions {
            proofs: Some(&table),
            ..Default::default()
        },
    )?;
    for next in [checked, fixture(EVIDENCE, PseudoOptions::default())?] {
        let status = next.proof_status().clone();
        let accounting = f.refresh(next);
        assert_eq!(accounting.invalidate, Invalidation::Accounting);
        assert!(accounting.nodes.contains(&entry) && accounting.nodes.contains(&used));
        assert!(!accounting.nodes.contains(&unrelated));
        assert_eq!(f.proof_status(), &status);
        assert_eq!(f.proof_annotation(), Some(&note));
        assert_eq!(f.expression_name(expr), Some("input"));
        assert_eq!(f.display_hint(expr), Some(&hint));
        DecompVerifier::verify(&f)?;
    }
    let rebuilt = fixture(LOOP, PseudoOptions::default())?;
    let update = f.refresh(rebuilt);
    assert_eq!(update.invalidate, Invalidation::PreparedBody);
    assert_eq!(update.nodes.len(), f.nodes.len());
    assert!(f.proof_annotation().is_none() && f.expression_name(expr).is_none());
    assert_eq!(f.annotate_proof(note), Err(EditError::ProofSubjectMismatch));
    f.set_comment(Some("old policy".into()));
    let refitted = fixture_in_frame(
        LOOP,
        PseudoOptions::default(),
        FrameContract::AbiPrivateLocals,
    )?;
    assert_eq!(f.subject.body_id, refitted.subject.body_id);
    assert_eq!(
        f.refresh(refitted).invalidate,
        Invalidation::SemanticSubject
    );
    assert_eq!(f.comment(), None);
    Ok(())
}

#[test]
fn disproof_requires_replay_against_this_subject_and_arm() -> Test {
    let mut f = fixture(EVIDENCE, PseudoOptions::default())?;
    let args = vec![Bits::from_u64(Width::B32, 55), Bits::from_u64(Width::B1, 1)];
    assert_eq!(
        f.disprove_entry_exclusion(BranchArm::Else, args.clone()),
        Err(EditError::InvalidWitness)
    );
    f.disprove_entry_exclusion(BranchArm::Then, args)?;
    let proof: Value = serde_json::from_str(&f.to_json()?)?;
    assert_eq!(
        proof["functions"][0]["proof"]["witness"]["entry_arm"],
        "Then"
    );
    let mut other = fixture_in_frame(
        EVIDENCE,
        PseudoOptions::default(),
        FrameContract::AbiPrivateLocals,
    )?;
    assert_eq!(other.subject.body_id, f.subject.body_id);
    other.status = f.status;
    rejected(&other, "counterexample does not replay");
    Ok(())
}
