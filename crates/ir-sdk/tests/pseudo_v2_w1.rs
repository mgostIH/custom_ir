//! Canonical ownership, checked live presentation, and strict byte compatibility.
#![forbid(unsafe_code)]

use ir_analysis::{BodyOrigin, BodyView, body::AnalysisContext, frame::FrameContract};
use ir_core::{ast::BlockId, provenance::Site};
use ir_image::{PatchEdit, PatchSet};
use ir_sdk::{
    ByteLen, LiftDiscipline, Program, PseudoStyle, Revision,
    frozen::{FrozenCode, SnapshotOriginView, materialize},
    inspect::{
        DecompFunc, DecompSource, DecompVerifier, EditError, NodeId, NodeKind, PlanDisposition,
        ProofAnnotation, ProofAuthority, ProofCompleteness,
    },
    target::{Elf64, X86Reg},
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;
const HOST: &[u8] = include_bytes!("../../../tests/fixtures/link/host.elf");
const PAYLOAD: &[u8] = &[0x8d, 0x47, 0x01, 0xc3]; // lea eax, [rdi + 1]; ret

fn producer(program: &Program<Elf64>) -> TestResult<Revision<Elf64>> {
    // Replace one fixture function with `mov dword ptr [rdi], payload; ret`.
    let pc = program.function_by_name("host_fill")?.pc();
    let replacement = [&[0xc7, 0x07][..], PAYLOAD, &[0xc3]].concat();
    let before = program
        .read_bytes_at(pc, ByteLen::new(replacement.len()))?
        .bytes;
    let edit = PatchEdit::new(pc, before, replacement, None)?;
    Ok(program.apply_patch(PatchSet::from_edits(vec![edit])?)?)
}

fn assert_ownership(f: &DecompFunc, owner: &ir_analysis::CanonicalBody) -> TestResult {
    DecompVerifier::verify(f)?;
    assert!(std::ptr::eq(f.body(), owner));
    assert_eq!(f.body().origin(), BodyOrigin::Decoded);
    assert_eq!(f.subject().body_id, owner.id());
    assert_eq!(f.subject().entry, owner.address());
    let map = f.provenance();
    let mut shared_pc = false;
    let mut shared_value = false;
    let mut combined = false;
    for (n, node) in f.nodes().iter().enumerate() {
        let id = NodeId(n);
        let origins = map.origins(id).ok_or("missing node origins")?;
        combined |= origins.sites.len() > 1;
        if let Some(site) = node.site() {
            assert_eq!(map.statement(site), Some(id));
            assert!(origins.sites.contains(&site));
            assert!(map.for_site(site).contains(&id));
            if f.strict() {
                assert_eq!(
                    map.disposition(site),
                    Some(PlanDisposition::PreservedFallback)
                );
            }
            for source in owner
                .lookup_provenance(site)
                .into_iter()
                .flat_map(|bundle| bundle.iter())
            {
                assert!(origins.pcs.contains(&source.address));
                assert!(map.for_pc(source.address).contains(&id));
                shared_pc |= map
                    .for_pc(source.address)
                    .iter()
                    .filter(|&&id| f.nodes()[id.0].site().is_some())
                    .count()
                    > 1;
            }
        }
        for &value in &origins.values {
            assert!(map.for_value(value).contains(&id));
            shared_value |= map
                .for_value(value)
                .iter()
                .filter(|&&id| f.nodes()[id.0].site().is_some())
                .count()
                > 1;
        }
    }
    assert!(
        combined && shared_pc && shared_value,
        "expected shared sites, PCs and SSA uses"
    );
    Ok(())
}

fn proof(f: &DecompFunc) -> ProofAnnotation {
    ProofAnnotation {
        subject: f.subject().clone(),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        note: "reviewed input".into(),
    }
}

#[test]
fn static_entry_preserves_owner_context_and_unelided_strict_bytes() -> TestResult {
    let program = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let lifted = program
        .function_by_name("host_fill")?
        .lift(LiftDiscipline::Numeric)?;
    let f = lifted.decompile(PseudoStyle::Strict)?;
    assert_ownership(&f, &lifted.discovery().bodies[&lifted.entry()])?;
    assert_eq!(f.subject().target, lifted.machine());
    assert!(!f.zoom_at(f.subject().entry, 0)?.entry_omitted());
    assert_eq!(f.diagnostics(), lifted.discovery().graph.diagnostics);
    assert!(
        matches!(&f.subject().source, DecompSource::Image { digest, placement, discipline: LiftDiscipline::Numeric }
        if digest == program.digest() && *placement == ir_workbench::claim::index_placement(program.placement()))
    );
    let numeric = program.image().numeric();
    let readonly = ir_passes::ReadOnlyImage::new(numeric.spans())?;
    let context = AnalysisContext::from_image(
        program.image().abi(),
        FrameContract::AbiPrivateLocals,
        f.body().observation(),
        (!readonly.is_empty()).then_some(&readonly),
        BodyView::Canonical,
    );
    assert_eq!(f.subject().context, context);
    assert_eq!(
        f.render().as_bytes(),
        lifted.pseudo_listing(PseudoStyle::Strict)?.text.as_bytes()
    );
    Ok(())
}

#[test]
fn materialized_x86_uses_snapshot_key_empty_data_and_no_static_contract() -> TestResult {
    let program = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let revision = producer(&program)?;
    let frozen = materialize(&revision, revision.function_by_name("host_fill")?)?
        .output_buffer(X86Reg::RDI, ByteLen::new(PAYLOAD.len()))?
        .run()?;
    assert_eq!(frozen.bytes(), PAYLOAD);
    let lifted = frozen.entry_function()?.lift()?;
    let f = lifted.decompile(PseudoStyle::Strict)?;
    assert_ownership(&f, lifted.discovery_result().body())?;
    assert_eq!(f.subject().source, DecompSource::Frozen(frozen.key()));
    assert_eq!(f.subject().target, frozen.placement().target());
    assert!(lifted.discovery_result().readonly().is_empty());
    let context = AnalysisContext::from_image(
        frozen.placement().target().abi(),
        FrameContract::AbiPrivateLocals,
        f.body().observation(),
        None,
        BodyView::Canonical,
    );
    assert_eq!(f.subject().context, context);
    assert_eq!(
        f.render().as_bytes(),
        lifted.pseudo_listing(PseudoStyle::Strict)?.text.as_bytes()
    );
    let compact = lifted.decompile(PseudoStyle::BestEffort)?;
    assert_eq!(compact.subject(), f.subject());
    assert!(!compact.render().contains("load-bound"));

    // Reconstruct from the actual detached byte contract, not the AST JSON.
    // Origin authority cannot round-trip, but placement, lift policy, content
    // identity, and the complete projected function must.
    let restored = FrozenCode::<Elf64>::from_bytes_with_policy(
        frozen.placement().base(),
        frozen.bytes(),
        frozen.snapshot().policy(),
    )?;
    assert!(matches!(frozen.origin().view(), SnapshotOriginView::SandboxEvaluated { .. }));
    assert!(matches!(restored.origin().view(), SnapshotOriginView::DetachedBytes { .. }));
    let decoded = restored.entry_function()?.lift()?;
    assert!(decoded.discovery_result().readonly().is_empty());
    assert_eq!(decoded.key(), frozen.key());
    let round_trip = decoded.decompile(PseudoStyle::BestEffort)?;
    assert_ownership(&round_trip, decoded.discovery_result().body())?;
    assert!(!std::ptr::eq(round_trip.body(), compact.body()));
    assert_eq!(round_trip.subject(), compact.subject());
    assert_eq!(round_trip.to_json()?, compact.to_json()?);
    assert_eq!(decoded.decompile(PseudoStyle::Strict)?.render(), f.render());
    Ok(())
}

#[test]
fn live_edits_and_zoom_need_only_the_ast_and_leave_semantics_intact() -> TestResult {
    // Both the image and the complete discovery/analysis have gone away.
    let mut f = {
        let program = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
        program
            .function_by_name("host_visit")?
            .lift(LiftDiscipline::ProofLossless)?
            .decompile(PseudoStyle::BestEffort)?
    };
    let subject = f.subject().clone();
    let nodes = f.nodes().as_ptr();
    let expressions = f.expressions().as_ptr();
    let before = f.render();
    assert!(before.contains("fn host_visit("));
    assert_eq!(f.rename("bad\nname"), Err(EditError::InvalidName));
    assert_eq!(f.presentation_revision(), 0);
    f.rename("api::visit")?;
    f.set_comment(Some("review\n*/note".into()));
    assert_eq!(f.presentation_revision(), 2);
    assert!(
        matches!(&f.node(f.root()).ok_or("root")?.kind, NodeKind::Function { name, comment, .. }
        if name == "api::visit" && comment.as_deref() == Some("review\n*/note"))
    );
    assert_eq!(
        f.render(),
        before.replacen("fn host_visit(", "// review\\n* /note\nfn api::visit(", 1)
    );
    f.set_comment(None);
    assert!(!f.render().contains("review"));
    let zoom = f.zoom([BlockId(0)])?;
    let omitted = zoom.omitted().ok_or("missing boundary marker")?;
    assert_eq!(omitted.blocks + 1, f.body().function().blocks.len());
    assert!(omitted.boundary.iter().any(|e| e.from == BlockId(0)));
    assert_eq!(&subject, f.subject());
    assert_eq!(nodes, f.nodes().as_ptr());
    assert_eq!(expressions, f.expressions().as_ptr());
    assert!(f.provenance().statement(Site::Term(BlockId(0))).is_some());
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn proof_notes_reject_wrong_body_and_stale_revision_even_for_unchanged_ir() -> TestResult {
    let program = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let revision = producer(&program)?;
    let original = program
        .function_by_name("host_peek")?
        .lift(LiftDiscipline::Numeric)?
        .decompile(PseudoStyle::BestEffort)?;
    let unrelated = program
        .function_by_name("host_fill")?
        .lift(LiftDiscipline::Numeric)?
        .decompile(PseudoStyle::BestEffort)?;
    let mut current = revision
        .function_by_name("host_peek")?
        .lift(LiftDiscipline::Numeric)?
        .decompile(PseudoStyle::BestEffort)?;
    assert_eq!(original.subject().body_id, current.subject().body_id);
    assert_ne!(original.subject().source, current.subject().source);
    let text = current.render();
    for wrong in [&unrelated, &original] {
        assert_eq!(
            current.annotate_proof(proof(wrong)),
            Err(EditError::ProofSubjectMismatch)
        );
    }
    assert_eq!(current.presentation_revision(), 0);
    assert_eq!(current.render(), text);
    let note = proof(&current);
    current.rename("peek")?;
    current.annotate_proof(note)?;
    assert_eq!(current.presentation_revision(), 2);
    assert!(
        current
            .render()
            .contains("Proof note (descriptive): reviewed input")
    );
    DecompVerifier::verify(&current)?;
    Ok(())
}
