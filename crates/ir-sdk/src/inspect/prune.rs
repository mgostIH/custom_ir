//! Opt-in presentation proofs over the selected L1, before any report analysis.
use std::collections::BTreeMap;

use ir_analysis::{
    frame::FrameContract,
    view::{IrView, PreparedFunction, PreparedModule},
};
use ir_core::provenance::Address;
use ir_passes::ReadOnlyImage;
use ir_report::pseudo::{
    FunctionProofs, ProofAuthority, ProofCompleteness, ProofRun, ProofSource, ProofValidity,
    SiteReceiptAnnotation,
};
use ir_sat::{
    check::Scope,
    prune::{self, Budget},
};

/// Convert solver-neutral workbench [`EliminatedSiteNote`] values into
/// dependency-free `ir-report` [`SiteReceiptAnnotation`] records.
pub(crate) fn site_receipt_annotations(
    notes: Vec<ir_workbench::claim::EliminatedSiteNote>,
) -> Vec<SiteReceiptAnnotation> {
    notes
        .into_iter()
        .map(|n| SiteReceiptAnnotation {
            call_block: n.call_block,
            invocation: n.invocation,
            source: ProofSource::SatSmt,
            scope: Some(n.scope.as_str().to_owned()),
            observer: n.observer,
            validity: if n.premises.is_empty() {
                ProofValidity::Valid
            } else {
                ProofValidity::Conditional
            },
            premises: n.premises,
            completeness: if n.proof_complete {
                ProofCompleteness::Complete
            } else {
                ProofCompleteness::Partial
            },
            guard_status: n.guard_status,
            termination: n.termination,
            reads: n.reads,
            writes: n.writes,
            original_used: false,
        })
        .collect()
}

/// Attach verified site-receipt elimination annotations to `proofs[entry]` only
/// when every note's `(caller_entry, caller_body)` matches the exact analyzed
/// body. Deduplicates repeated notes and propagates annotation premises into
/// `slot.authority`.
pub(crate) fn attach_receipt_annotations(
    proofs: &mut BTreeMap<Address, FunctionProofs>,
    entry: Address,
    body_id: ir_analysis::body::BodyId,
    notes: Vec<ir_workbench::claim::EliminatedSiteNote>,
) {
    let checked: Vec<_> = notes
        .into_iter()
        .filter(|n| n.caller_entry == entry && n.caller_body == Some(body_id))
        .collect();
    if checked.is_empty() {
        return;
    }
    let converted = site_receipt_annotations(checked);
    let slot = proofs.entry(entry).or_insert_with(|| FunctionProofs {
        subject_entry: Some(entry),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(
            Some("receipt_elimination".into()),
            ProofCompleteness::Complete,
            Vec::new(),
        ),
        constants: BTreeMap::new(),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    });
    if slot.subject_entry != Some(entry) || slot.body_id != Some(body_id) {
        return;
    }
    for ann in converted {
        if ann.completeness == ProofCompleteness::Partial {
            slot.authority.completeness = ProofCompleteness::Partial;
        }
        for p in &ann.premises {
            if !slot.authority.premises.contains(p) {
                slot.authority.premises.push(p.clone());
            }
        }
        if !slot.authority.premises.is_empty() {
            slot.authority.validity = ProofValidity::Conditional;
        }
        if let Some(existing) = slot.site_receipts.iter_mut().find(|existing| {
            existing.call_block == ann.call_block
                && existing.invocation == ann.invocation
                && existing.observer == ann.observer
                && existing.scope == ann.scope
        }) {
            if ann.completeness == ProofCompleteness::Partial {
                existing.completeness = ProofCompleteness::Partial;
            }
            if ann.guard_status == "guarded" {
                existing.guard_status = "guarded".into();
            }
            for p in &ann.premises {
                if !existing.premises.contains(p) {
                    existing.premises.push(p.clone());
                }
            }
            existing.premises.sort();
            if !existing.premises.is_empty() {
                existing.validity = ProofValidity::Conditional;
            }
            continue;
        }
        slot.site_receipts.push(ann);
    }
}

/// Assumptions of the actual lift, including those already baked into a
/// specialized residual before the bounded solver sees it.
#[derive(Clone, Copy, Default)]
pub(super) struct Policy {
    pub declared: bool,
    pub mxcsr: ir_index::MxcsrAssumption,
    pub assume_aligned_loads: bool,
    pub n64_immutable_payload: bool,
    pub assume_canonical_addresses: bool,
}

// Outcomes describe the attempted projections, not the completeness of
// the function proof. Keep solver types and budget details on the SDK side.
fn planner_run(scope: &mut String, outcome: prune::PlanOutcome) -> ProofRun {
    use prune::{Interruption, PlanOutcome, SkipReason};
    use std::fmt::Write;

    match outcome {
        PlanOutcome::Complete => ProofRun::Complete,
        PlanOutcome::Skipped(reason) => {
            scope.push_str(match reason {
                SkipReason::NoCandidates => "; skipped: no candidates",
                SkipReason::OpenControl => "; skipped: open control flow",
                SkipReason::Unsupported => "; skipped: unsupported projection",
                SkipReason::Loop => "; skipped: loop",
                SkipReason::Inexact => "; skipped: inexact projection",
            });
            ProofRun::Skipped
        }
        PlanOutcome::Interrupted(reason) => {
            match reason {
                Interruption::Sites => scope.push_str("; interrupted: site limit"),
                Interruption::Budget(limit) => write!(scope, "; interrupted: {limit}").expect("String"),
                Interruption::Solver => scope.push_str("; interrupted: solver"),
            }
            ProofRun::Interrupted
        }
    }
}

pub(super) fn prepare(
    module: &mut PreparedModule<'_>,
    abi: &arch_common::Abi<'_>,
    view: IrView,
    frame: FrameContract,
    readonly: &[(u64, &[u8])],
    roots: Option<&[Address]>,
    policy: Policy,
) -> Result<BTreeMap<Address, FunctionProofs>, String> {
    let mut notes = BTreeMap::new();
    let mut premises = Vec::new();
    if policy.assume_canonical_addresses {
        premises.push("assume-canonical-memory-and-control-targets".into());
    }
    if policy.mxcsr == ir_index::MxcsrAssumption::DefaultControlsAtOpSites {
        premises.push("assume-default-mxcsr".into());
    }
    if policy.assume_aligned_loads {
        premises.push("assume-aligned-loads".into());
    }
    if policy.n64_immutable_payload {
        premises.push("n64-immutable-payload".into());
    }
    let readonly = ReadOnlyImage::new(readonly)?;
    let budget = Budget::default();
    let limits = budget.per_site;
    let frame_name = match frame {
        FrameContract::AbiPrivateLocals => "ABI-private locals",
        FrameContract::StrictFlatMemory => "strict flat memory",
    };
    let scope = format!(
        "{}, {frame_name}, admitted immutable image ranges; bounded SMT: sites={}, \
         max_blocks: {}, max_ops: {}, max_ticks: {}, max_calls: {}, max_gates: {}, max_table_cells: {}",
        view.name(), budget.sites, limits.max_blocks, limits.max_ops, limits.max_ticks,
        limits.max_calls, limits.max_gates, limits.max_table_cells
    );
    let authority = |scope, run| ProofAuthority {
        run: Some(run),
        ..ProofAuthority::sat_smt(Some(scope), ProofCompleteness::Partial, premises.clone())
    };
    let bounded = |outcome, has_facts: bool| {
        let mut detail = scope.clone();
        let run = planner_run(&mut detail, outcome);
        if !has_facts {
            detail.push_str("; no verified branch or constant");
        }
        authority(detail, run)
    };
    let private = matches!(frame, FrameContract::AbiPrivateLocals).then_some(abi);
    let proof_contract = |context| prune::Contract {
        readonly: &readonly,
        abi,
        context: Some(context),
        frame,
        ordinary_ram: false,
    };
    // Plan against the same original CFG. Apply only after releasing its borrow;
    // in the common no-change case the prepared module can stay borrowed.
    let mut patches = Vec::new();
    for (&entry, body) in module.bodies.iter() {
        let f = body.function();
        if roots.is_some_and(|roots| !roots.contains(&entry)) {
            continue;
        }
        let reason = if policy.declared {
            Some("declared callee contracts preclude machine proof")
        } else if f.blocks.len() > 256 {
            Some("SMT budget: more than 256 blocks")
        } else if f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > 4096 {
            Some("SMT budget: more than 4096 instructions")
        } else {
            None
        };
        let incomplete = |authority| FunctionProofs {
            subject_entry: Some(entry),
            body_id: Some(body.id()),
            authority,
            ..Default::default()
        };
        if let Some(reason) = reason {
            notes.insert(entry, incomplete(authority(reason.into(), ProofRun::Skipped)));
            continue;
        }
        let prepared = PreparedFunction::from_body(body.clone(), &readonly, private, false)?;
        let solver = Scope::new(&prepared, budget.per_site);
        let provenance = body.provenance();
        let contract = proof_contract(entry.context);
        let proof = prune::plan(
            &solver,
            provenance,
            contract.abi,
            budget.sites,
            contract.context,
        )?;
        let outcome = proof.outcome();
        if proof.changes_cfg() {
            patches.push((entry, proof));
        } else if proof.has_constants() {
            let constants = proof.into_constants(f, provenance, contract)?;
            notes.insert(
                entry,
                FunctionProofs {
                    subject_entry: Some(entry),
                    body_id: Some(body.id()),
                    authority: bounded(outcome, true),
                    constants,
                    branches: Vec::new(),
                    site_receipts: Vec::new(),
                },
            );
        } else {
            notes.insert(entry, incomplete(bounded(outcome, false)));
        }
    }
    if !patches.is_empty() {
        let bodies = module.bodies.to_mut();
        for (entry, proof) in patches {
            let outcome = proof.outcome();
            let body = bodies
                .get_mut(&entry)
                .ok_or("prune plan lost its function")?;
            let mut f = body.function().clone();
            let mut src = body.provenance().clone();
            let applied = proof.apply(&mut f, &mut src, proof_contract(entry.context))?;
            let branches = applied.branches.into_iter().map(|branch| {
                let from = branch.source.map_or_else(|| format!("pre-prune bb{}", branch.original_block.0), |at| format!("@{:#x}", at.pc));
                let mut target = format!("pre-prune bb{}", branch.original_dead_target.0);
                if let Some(at) = branch.dead_target_source { target.push_str(&format!(" @{:#x}", at.pc)); }
                format!("sat-smt pruned: branch {from} -> {target} unreachable (UNSAT under {scope})")
            }).collect();
            let product = ir_passes::VerifiedBody::new(f, src, body.observation())?;
            let new_body =
                std::sync::Arc::new(ir_analysis::CanonicalBody::standalone(entry, product));
            let body_id = new_body.id();
            *body = new_body;
            notes.insert(
                entry,
                FunctionProofs {
                    subject_entry: Some(entry),
                    body_id: Some(body_id),
                    authority: bounded(outcome, true),
                    branches,
                    constants: applied.constants,
                    site_receipts: Vec::new(),
                },
            );
        }
    }
    Ok(notes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::discover::{Discovery, Limits};
    use ir_core::{
        ast::{BlockId, ContextId, Term},
        provenance::{Provenance, Site, SourceInst},
        text::parse,
    };
    use ir_report::{
        dossier::{Image, Input, Supplements},
        pseudo::PseudoOptions,
    };
    use std::borrow::Cow;

    const ENTRY: Address = Address {
        context: ContextId(0),
        pc: 0x1000,
    };
    const ABI: &arch_common::Abi<'static> = &arch_common::abi::SYSV;
    const FRAME: FrameContract = FrameContract::StrictFlatMemory;
    const OPAQUE: &str = "fn @opaque(%x: bv32) -> bv32 { entry:
        %y: bv32 = add %x, 1:bv32
        %prod: bv32 = mul %x, %y
        %odd: bv1 = trunc[bv1] %prod
        br_if %odd, dead, alive
      dead:
        call 0:bv32, 0x3000:bv64, alive
      alive:
        ret 42:bv32
    }";

    fn fixture(text: &str) -> Result<PreparedModule<'static>, String> {
        let bundle = |pc| {
            std::sync::Arc::from([SourceInst {
                address: Address { pc, ..ENTRY },
                bytes: Box::new([0x90]),
            }])
        };
        let f = parse(text)?;
        let p: Provenance = f
            .blocks
            .iter()
            .enumerate()
            .map(|(n, _)| (Site::Term(BlockId(n as u32)), bundle(ENTRY.pc + n as u64)))
            .collect();
        PreparedModule::single(ENTRY, f, p)
    }

    fn decompile(
        module: &PreparedModule<'_>,
        proofs: Option<&BTreeMap<Address, FunctionProofs>>,
    ) -> Result<ir_report::pseudo::DecompFunc, String> {
        let analysis = module.analyze(ABI, 1000, FRAME, &[])?;
        let names = BTreeMap::from([(
            Address {
                pc: 0x3000,
                ..ENTRY
            },
            "dead_call".into(),
        )]);
        let input = Input {
            module: "test",
            isa: "x86",
            abi_name: "sysv",
            abi: ABI,
            image: Image {
                origin: "test",
                digest: None,
                mappings: &[],
                readonly: &[],
                placement: ir_index::ImagePlacement::Unmapped,
                readonly_contract: Default::default(),
            },
            discovery: &Discovery::default(),
            view: IrView::Canonical,
            functions: module,
            provenance: module,
            analysis: &analysis,
            memory: ir_passes::MemoryContract::Normal,
            frame: FRAME,
            limits: Limits::default(),
            supplements: Supplements {
                names: Some(&names),
                ..Default::default()
            },
        };
        ir_report::pseudo::decompile_report(
            &input,
            ENTRY,
            &PseudoOptions {
                proofs,
                ..Default::default()
            },
            None,
        )
        .map_err(|e| e.to_string())
    }

    fn render(
        module: &PreparedModule<'_>,
        proofs: Option<&BTreeMap<Address, FunctionProofs>>,
    ) -> Result<String, String> {
        Ok(decompile(module, proofs)?.render())
    }

    #[test]
    fn successful_bounded_prune_is_partial_even_with_a_proved_branch() -> Result<(), String> {
        let mut module = fixture(OPAQUE)?;
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        let facts = &proofs[&ENTRY];
        assert!(!facts.branches.is_empty());
        assert_eq!(facts.authority.completeness, ProofCompleteness::Partial);
        assert_eq!(facts.authority.run, Some(ProofRun::Complete));
        for note in &facts.branches {
            assert!(note.contains("canonical_discovery_l1") && !note.contains("Limits {"), "{note}");
        }
        let ast = decompile(&module, Some(&proofs))?;
        let ir_report::pseudo::ProofStatus::Incomplete { reason } = ast.proof_status() else {
            panic!("a successful site is not a whole-body proof");
        };
        let budget = Budget::default();
        for field in [
            format!("sites={}", budget.sites),
            format!("max_blocks: {}", budget.per_site.max_blocks),
            format!("max_ops: {}", budget.per_site.max_ops),
            format!("max_ticks: {}", budget.per_site.max_ticks),
        ] {
            assert!(reason.contains(&field), "{reason}");
        }
        Ok(())
    }

    #[test]
    fn proof_run_is_typed_even_without_a_branch_or_constant() -> Result<(), String> {
        use std::fmt::Write;

        // More independent, nonconstant return values than the projection
        // cap force an interruption without relying on a timeout.
        let n = Budget::default().sites + 1;
        let mut many = format!("fn @many(%x: bv8) -> ({}) {{ entry:\n", vec!["bv8"; n].join(", "));
        for i in 0..n {
            writeln!(many, "%v{i}: bv8 = add %x, {i}:bv8").expect("String");
        }
        let values = (0..n).map(|i| format!("%v{i}")).collect::<Vec<_>>().join(", ");
        writeln!(many, "ret {values}\n}}").expect("String");

        for (src, expected, detail) in [
            ("fn @live(%x: bv8) -> bv8 { entry: %y: bv8 = add %x, 1:bv8\nret %y }", "complete", "no verified branch or constant"),
            ("fn @noop() -> () { entry: ret }", "skipped", "no candidates"),
            (many.as_str(), "interrupted", "site limit"),
        ] {
            let mut module = fixture(src)?;
            let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Policy::default())?;
            let facts = &proofs[&ENTRY];
            assert!(facts.constants.is_empty() && facts.branches.is_empty());
            let ast = decompile(&module, Some(&proofs))?;
            let text = ast.render();
            assert!(text.contains(&format!("SMT: run {expected}; coverage partial")), "{text}");
            let json = ast.to_json().map_err(|e| e.to_string())?;
            let doc: serde_json::Value = serde_json::from_str(&json).map_err(|e| e.to_string())?;
            let proof = &doc["functions"][0]["proof"];
            assert_eq!(proof["run"], expected, "{proof}");
            for key in ["scope", "reason"] {
                let note = proof[key].as_str().ok_or("missing proof detail")?;
                assert!(note.contains(detail), "{note}");
                for debug in ["Limits {", "outcome=", "(Complete)", "Skipped(", "Interrupted(", "StrictFlatMemory"] {
                    assert!(!note.contains(debug), "{note}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn lift_assumptions_survive_conditional_pruning() -> Result<(), String> {
        let mut module = fixture(OPAQUE)?;
        let policy = Policy {
            assume_aligned_loads: true,
            n64_immutable_payload: true,
            ..Default::default()
        };
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            policy,
        )?;
        let facts = &proofs[&ENTRY];
        assert!(!facts.branches.is_empty());
        assert_eq!(facts.authority.validity, ProofValidity::Conditional);
        assert_eq!(
            facts.authority.premises,
            ["assume-aligned-loads", "n64-immutable-payload"]
        );
        let ast = decompile(&module, Some(&proofs))?;
        assert!(
            ast.render()
                .contains("partial; conditional: assume-aligned-loads, n64-immutable-payload")
        );
        let doc: serde_json::Value =
            serde_json::from_str(&ast.to_json().map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        let proof = &doc["functions"][0]["proof"];
        assert_eq!(proof["status"], "Incomplete");
        assert_eq!(proof["validity"], "Conditional");
        assert_eq!(
            proof["premises"],
            serde_json::json!(facts.authority.premises)
        );
        Ok(())
    }

    #[test]
    fn canonical_address_premise_is_recorded_on_incomplete_proof() -> Result<(), String> {
        let mut module = fixture(
            "fn @noop(%x: bv32) -> () { entry: ret }",
        )?;
        let policy = Policy {
            assume_canonical_addresses: true,
            ..Default::default()
        };
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            policy,
        )?;
        let facts = &proofs[&ENTRY];
        assert_eq!(facts.authority.completeness, ProofCompleteness::Partial);
        assert_eq!(facts.authority.validity, ProofValidity::Conditional);
        assert_eq!(
            facts.authority.premises,
            ["assume-canonical-memory-and-control-targets"]
        );
        let ast = decompile(&module, Some(&proofs))?;
        let doc: serde_json::Value =
            serde_json::from_str(&ast.to_json().map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        let proof = &doc["functions"][0]["proof"];
        assert_eq!(proof["status"], "Incomplete");
        assert_eq!(proof["validity"], "Conditional");
        assert_eq!(
            proof["premises"],
            serde_json::json!(["assume-canonical-memory-and-control-targets"])
        );
        Ok(())
    }

    #[test]
    fn large_body_reports_incomplete_without_changing_identity() -> Result<(), String> {
        use std::fmt::Write;
        let mut text = String::from("fn @large() -> () { entry: jump b0\n");
        for i in 0..400 {
            writeln!(text, "b{i}: jump b{}", i + 1).expect("String");
        }
        text.push_str("b400: ret }");
        let mut module = fixture(&text)?;
        let original = module.bodies[&ENTRY].id();
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        let facts = &proofs[&ENTRY];
        assert_eq!(module.bodies[&ENTRY].id(), original);
        assert_eq!(facts.body_id, Some(original));
        assert_eq!(facts.authority.completeness, ProofCompleteness::Partial);
        assert_eq!(facts.authority.run, Some(ProofRun::Skipped));
        assert!(
            facts
                .authority
                .scope
                .as_deref()
                .is_some_and(|reason| reason.contains("256 blocks"))
        );
        assert!(facts.constants.is_empty() && facts.branches.is_empty());
        Ok(())
    }

    #[test]
    fn smt_prune_opaque_branch_and_keep_surviving_provenance() -> Result<(), String> {
        let mut module = fixture(OPAQUE)?;
        let original = render(&module, None)?;
        assert!(original.contains("dead_call("), "{original}");
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        let output = render(&module, Some(&proofs))?;
        assert!(
            output.contains(
                "sat-smt pruned: branch @0x1000 -> pre-prune bb1 @0x1001 unreachable (UNSAT"
            ) && !output.contains("dead_call("),
            "{output}"
        );
        assert_eq!(
            module.bodies[&ENTRY].provenance()[&Site::Term(BlockId(1))][0]
                .address
                .pc,
            0x1002
        );
        Ok(())
    }

    #[test]
    fn smt_prune_correlated_guard_removes_only_the_dead_phi_incoming_edge() -> Result<(), String> {
        let mut module = fixture(
            "fn @correlated(%a: bv32) -> bv32 { entry:
            %lo: bv1 = ult %a, 5:bv32
            br_if %lo, inner, exit(%a)
          inner:
            %hi: bv1 = ult 10:bv32, %a
            br_if %hi, dead, exit(5:bv32)
          dead:
            call 0:bv32, 0x3000:bv64, exit(99:bv32)
          exit(%ret: bv32):
            ret %ret
        }",
        )?;
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        let f = module.bodies[&ENTRY].function();
        assert_eq!(f.blocks.len(), 3);
        assert!(matches!(f.blocks[0].term, Term::BranchIf { .. }));
        assert!(
            matches!(&f.blocks[1].term, Term::Jump(edge) if edge.block == BlockId(2) && edge.args.len() == 1)
        );
        assert_eq!(f.blocks[2].params.len(), 1);
        let output = render(&module, Some(&proofs))?;
        assert!(
            output.contains("sat-smt pruned: branch @0x1001") && !output.contains("dead_call("),
            "{output}"
        );
        Ok(())
    }

    #[test]
    fn smt_prune_folds_a_unique_nonliteral_mba_result() -> Result<(), String> {
        let mut module = fixture(
            "fn @mba(%x: bv32, %y: bv32) -> bv32 { entry:
            %xor: bv32 = xor %x, %y
            %and: bv32 = and %x, %y
            %twice: bv32 = mul %and, 2:bv32
            %mixed: bv32 = add %xor, %twice
            %sum: bv32 = add %x, %y
            %zero: bv32 = sub %mixed, %sum
            %value: bv32 = add %zero, 42:bv32
            ret %value
        }",
        )?;
        let proofs = prepare(
            &mut module,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        let ast = decompile(&module, Some(&proofs))?;
        assert!(!proofs[&ENTRY].constants.is_empty());
        assert!(matches!(
            ast.proof_status(),
            ir_report::pseudo::ProofStatus::Incomplete { .. }
        ));
        let output = ast.render();
        assert!(
            output.contains("return (0x2a:bv32 /* proved by sat-smt (partial) */)"),
            "{output}"
        );
        Ok(())
    }

    #[test]
    fn smt_prune_rejects_live_budget_exhausted_and_inexact_projections() -> Result<(), String> {
        let default = Budget::default().per_site;
        for (text, limits) in [
            (
                "fn @live(%x: bv1) -> bv32 { entry: br_if %x, yes, no\n yes: ret 1:bv32\n no: ret 0:bv32 }",
                default,
            ),
            (
                OPAQUE,
                ir_sat::path::Limits {
                    max_ticks: 0,
                    ..default
                },
            ),
            (
                "fn @mutable(%ptr: bv64) -> bv32 { entry:
                %x: bv32 = read_mem[bv32, le, align=1] %ptr
                %y: bv32 = add %x, 1:bv32
                %prod: bv32 = mul %x, %y
                %odd: bv1 = trunc[bv1] %prod
                br_if %odd, yes, no
              yes: ret 1:bv32
              no: ret 0:bv32
            }",
                default,
            ),
        ] {
            let f = parse(text)?;
            let readonly = ReadOnlyImage::new(&[])?;
            let prepared = PreparedFunction::new(Cow::Borrowed(&f), &readonly, None, false)?;
            let proofs = prune::plan(
                &Scope::new(&prepared, limits),
                &Provenance::new(),
                ABI,
                4,
                None,
            )?;
            assert!(!proofs.changes_cfg() && !proofs.has_constants(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn smt_prune_refuses_open_jump_that_can_reenter_with_different_registers() -> Result<(), String>
    {
        // RDI can point at join: taking escape then executing join makes EAX odd.
        // The explicit CFG alone sees only normal -> join, where EAX is even.
        let text = "fn @reentry(%choose_escape: bv1) -> bv32 { entry:
            br_if %choose_escape, escape, normal
          escape:
            write_reg[0, bv32] 1:bv32
            %rdi: bv64 = read_reg[7, bv64]
            indirect_jump 0:bv32, %rdi
          normal:
            %edx: bv32 = read_reg[2, bv32]
            %next: bv32 = add %edx, 1:bv32
            %even: bv32 = mul %edx, %next
            write_reg[0, bv32] %even
            jump joined
          joined:
            %eax: bv32 = read_reg[0, bv32]
            %odd: bv1 = trunc[bv1] %eax
            br_if %odd, yes, no
          yes:
            ret 1:bv32
          no:
            ret 0:bv32
        }";
        let mut open = fixture(text)?;
        let before = open.bodies[&ENTRY].function().clone();
        let proofs = prepare(
            &mut open,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        assert!(proofs[&ENTRY].authority.completeness == ProofCompleteness::Partial);
        assert_eq!(open.bodies[&ENTRY].function(), &before);
        let mut closed = fixture(&text.replace("indirect_jump 0:bv32, %rdi", "ret 1:bv32"))?;
        let proofs = prepare(
            &mut closed,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        Ok(())
    }

    #[test]
    fn smt_prune_refuses_synthetic_bailouts_on_other_paths() -> Result<(), String> {
        let text = "fn @partial(%unsupported: bv1, %x: bv32) -> bv32 { entry:
            br_if %unsupported, unknown, known
          unknown:
            TRAP
          known:
            %y: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %y
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, yes, no
          yes:
            ret 1:bv32
          no:
            ret 0:bv32
        }";
        for reason in [
            "unimplemented",
            "fp_control_state",
            "fp_subnormal",
            "fp_rounding_mode",
        ] {
            for trap in [
                format!("trap_exit[{reason}]"),
                format!("trap[{reason}]\nret 7:bv32"),
            ] {
                let mut module = fixture(&text.replace("TRAP", &trap))?;
                let before = module.bodies[&ENTRY].function().clone();
                let proofs = prepare(
                    &mut module,
                    ABI,
                    IrView::Canonical,
                    FRAME,
                    &[],
                    None,
                    Policy::default(),
                )?;
                assert!(
                    proofs[&ENTRY].authority.completeness == ProofCompleteness::Partial
                        && module.bodies[&ENTRY].function() == &before,
                    "{trap}"
                );
            }
        }
        let mut closed = fixture(&text.replace("TRAP", "trap_exit[42]"))?;
        let proofs = prepare(
            &mut closed,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy::default(),
        )?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        Ok(())
    }

    #[test]
    fn strict_memory_allows_pruning_with_a_proved_stackless_bx_lr() -> Result<(), String> {
        let mut module = fixture(
            "fn @leaf(%x: bv32) -> () { entry:
            %y: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %y
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, dead, alive
          dead:
            trap_exit[42]
          alive:
            %lr: bv32 = read_reg[14, bv32]
            %thumb: bv1 = trunc[bv1] %lr
            %mode: bv32 = zext[bv32] %thumb
            %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %lr, %mask
            indirect_jump %mode, %pc
        }",
        )?;
        let proofs = prepare(
            &mut module,
            &arch_common::abi::AAPCS,
            IrView::Canonical,
            FrameContract::StrictFlatMemory,
            &[],
            None,
            Policy::default(),
        )?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        assert!(matches!(
            module.bodies[&ENTRY].function().blocks[1].term,
            Term::IndirectJump { .. }
        ));
        Ok(())
    }

    #[test]
    fn smt_prune_rejects_declared_bodies() -> Result<(), String> {
        let mut declared = fixture(OPAQUE)?;
        let before = declared.bodies[&ENTRY].function().clone();
        let proofs = prepare(
            &mut declared,
            ABI,
            IrView::Canonical,
            FRAME,
            &[],
            None,
            Policy {
                declared: true,
                ..Default::default()
            },
        )?;
        assert!(proofs[&ENTRY].authority.completeness == ProofCompleteness::Partial);
        assert_eq!(declared.bodies[&ENTRY].function(), &before);
        Ok(())
    }

    #[test]
    fn attach_receipt_annotations_checks_body_identity_dedups_and_propagates_premises()
    -> Result<(), String> {
        let module = fixture(OPAQUE)?;
        let body_id = module.bodies[&ENTRY].id();
        let other_id = fixture("fn @other() -> bv32 { entry: ret 0:bv32 }")?.bodies[&ENTRY].id();
        let note = |caller_body, call_block, premise: Option<&str>, complete| {
            ir_workbench::claim::EliminatedSiteNote {
                caller_body: Some(caller_body),
                caller_entry: ENTRY,
                call_block,
                invocation: Address {
                    pc: 0x3000,
                    ..ENTRY
                },
                claim: "eq_call".into(),
                scope: ir_workbench::claim::ConclusionScope::Machine,
                observer: "x86_canonical48".into(),
                premises: premise.into_iter().map(str::to_owned).collect(),
                proof_complete: complete,
                guard_status: "always_satisfied".into(),
                termination: "total".into(),
                reads: "empty".into(),
                writes: "preserve".into(),
            }
        };
        let mut proofs = BTreeMap::new();
        // Wrong caller_body must be ignored completely.
        attach_receipt_annotations(
            &mut proofs,
            ENTRY,
            body_id,
            vec![note(other_id, BlockId(1), None, true)],
        );
        assert!(proofs.is_empty());
        // Matching caller_body attaches, deduplicates, and propagates partial + premises.
        attach_receipt_annotations(
            &mut proofs,
            ENTRY,
            body_id,
            vec![
                note(body_id, BlockId(1), Some("mxcsr"), false),
                note(body_id, BlockId(1), Some("mxcsr"), false),
            ],
        );
        assert_eq!(proofs[&ENTRY].site_receipts.len(), 1);
        assert_eq!(
            proofs[&ENTRY].authority.completeness,
            ProofCompleteness::Partial
        );
        assert_eq!(
            proofs[&ENTRY].authority.validity,
            ProofValidity::Conditional
        );
        assert_eq!(proofs[&ENTRY].authority.premises, vec!["mxcsr".to_string()]);
        let rendered = render(&module, Some(&proofs))?;
        assert!(
            rendered.contains("receipt@0x3000/ctx0:") && rendered.contains("original_used=false"),
            "{rendered}"
        );
        assert!(
            rendered.contains("completeness=partial") && rendered.contains("validity=conditional"),
            "{rendered}"
        );
        Ok(())
    }
}
