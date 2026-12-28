use std::{io, sync::Arc};

use ir_analysis::{
    discover::{Discovery, Limits},
    frame::FrameContract,
    view::{IrView, LiftDiscipline, PreparedModule},
};
use ir_core::{
    MemoryContract,
    ast::{BlockId, ContextId, Width},
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};

use super::*;
use crate::dossier::{Image, Supplements};

mod pass2;
mod wave2;
mod wave3;
thread_local! {
    static ANALYSIS_RUNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

const ENTRY: Address = Address {
    context: ContextId(0),
    pc: 0x1000,
};
const LOOP: &str = "fn @swap(%x: bv32, %y: bv32, %left: bv1, %again: bv1) -> bv32 {
entry:
    jump head(%x, %y)
head(%a: bv32, %b: bv32):
    br_if %left, first, second
first:
    barrier[1]
    jump head(%b, %a)
second:
    br_if %again, head(%a, %b), done
done:
    ret %b
}";

// Standalone L1 fixtures exercise exact CFG shapes without a machine
// canonicalization pass changing the block numbering or parallel edges.
fn fixture(text: &str, opts: PseudoOptions<'_>) -> Result<DecompFunc, Box<dyn std::error::Error>> {
    fixture_in_frame(text, opts, FrameContract::StrictFlatMemory)
}

pub(super) fn fixture_in_frame(
    text: &str,
    opts: PseudoOptions<'_>,
    frame: FrameContract,
) -> Result<DecompFunc, Box<dyn std::error::Error>> {
    fixture_with_overlay(text, opts, frame, None)
}

fn fixture_with_overlay(
    text: &str,
    opts: PseudoOptions<'_>,
    frame: FrameContract,
    overlay: Option<&dyn PresentationOverlay>,
) -> Result<DecompFunc, Box<dyn std::error::Error>> {
    let body = parse(text)?;
    let mut source = Provenance::new();
    for (n, b) in body.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        let bundle: Arc<[SourceInst]> = Arc::from([SourceInst {
            address: Address {
                pc: ENTRY.pc + n as u64,
                ..ENTRY
            },
            bytes: Box::new([]),
        }]);
        for i in 0..b.insts.len() {
            source.insert(Site::Inst(block, i), Arc::clone(&bundle));
        }
        source.insert(Site::Term(block), bundle);
    }
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, body, source)?;
    let module = PreparedModule::canonical_entry(&discovery, ENTRY)?;
    let abi = &arch_common::abi::SYSV;
    ANALYSIS_RUNS.with(|count| count.set(count.get() + 1));
    let analysis = module.analyze(abi, 100_000, frame, &[])?;
    let input = Input {
        module: "fixture",
        isa: "x86",
        abi_name: abi.name,
        abi,
        image: Image {
            origin: "fixture",
            digest: None,
            mappings: &[],
            readonly: &[],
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
    let mut result = None;
    render_pseudo_inner(
        &mut Vec::new(),
        &input,
        &opts,
        overlay,
        Some(ENTRY),
        |out, plan| {
            let preamble = String::from_utf8(std::mem::take(out)).map_err(io::Error::other)?;
            result = Some(lower::lower(
                plan,
                &module.bodies[&ENTRY],
                arch_common::MachineTarget::X86_SYSV,
                DecompSource::Image {
                    digest: "fixture".into(),
                    placement: input.image.placement,
                    discipline: LiftDiscipline::Numeric,
                },
                preamble,
            )?);
            Ok(())
        },
    )?;
    let function = result.ok_or("unselected test fixture")?;
    let legacy = render_pseudo_to_string(&input, &opts, overlay)?;
    assert_eq!(function.render().as_bytes(), legacy.as_bytes());
    Ok(function)
}

#[test]
fn folded_sites_and_values_have_multiple_owners_without_duplicating_effects()
-> Result<(), Box<dyn std::error::Error>> {
    let f = fixture(
        "fn @fold(%x: bv32) -> bv32 {
        entry:
            %y: bv32 = sub %x, 2:bv32
            ret %y
    }",
        PseudoOptions::default(),
    )?;
    let def = Site::Inst(BlockId(0), 0);
    let ret = Site::Term(BlockId(0));
    let map = f.provenance();
    assert_eq!(map.disposition(def), Some(PlanDisposition::FoldedInto(ret)));
    let use_node = map.statement(ret).ok_or("return")?;
    let def_node = map.statement(def).ok_or("definition")?;
    let value = f.body().function().blocks[0].insts[0].results[0].id;
    for owners in [map.for_site(def), map.for_value(value), map.for_pc(ENTRY)] {
        assert!(owners.contains(&use_node) && owners.contains(&def_node));
    }
    assert_eq!(map.origins(use_node).ok_or("sources")?.sites, [def, ret]);
    assert!(
        map.for_pc(Address {
            context: ContextId(1),
            ..ENTRY
        })
        .is_empty()
    );
    Ok(())
}

#[test]
fn multi_latch_loop_keeps_both_parallel_transfers_and_cut_edges()
-> Result<(), Box<dyn std::error::Error>> {
    let f = fixture(LOOP, PseudoOptions::default())?;
    assert!(f.nodes().iter().any(|n| matches!(&n.kind,
        NodeKind::Loop { header: BlockId(1), latches } if *latches == [BlockId(2), BlockId(3)])));
    let zoom = f.zoom([BlockId(1)])?;
    let cut = zoom.omitted.ok_or("expected omitted blocks")?;
    assert_eq!(cut.blocks, 4);
    assert_eq!(cut.sites, 5);
    assert_eq!(cut.boundary.len(), 5);
    let arguments = |from: BlockId| -> Vec<_> {
        cut.boundary
            .iter()
            .find(|e| e.from == from)
            .expect("latch")
            .edge
            .bindings
            .iter()
            .map(|b| f.expression(b.argument).expect("argument").value())
            .collect()
    };
    let params = &f.body().function().blocks[1].params;
    assert_eq!(
        arguments(BlockId(2)),
        [Some(params[1].id), Some(params[0].id)]
    );
    assert_eq!(
        arguments(BlockId(3)),
        [Some(params[0].id), Some(params[1].id)]
    );
    assert!(f.zoom((0..5).map(BlockId))?.omitted.is_none());
    assert_eq!(f.zoom([]).expect_err("empty"), EditError::EmptySelection);
    assert_eq!(
        f.zoom([BlockId(8)]).expect_err("unknown"),
        EditError::UnknownBlock(BlockId(8))
    );
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn irreducible_region_has_two_labels_and_one_copy_of_each_effect()
-> Result<(), Box<dyn std::error::Error>> {
    let f = fixture(
        "fn @cross(%a: bv1, %b: bv1) -> () {
        entry: br_if %a, left, right
        left:
            barrier[1]
            jump right
        right:
            barrier[2]
            br_if %b, left, exit
        exit: ret
    }",
        PseudoOptions::default(),
    )?;
    assert!(
        f.nodes()
            .iter()
            .any(|n| matches!(&n.kind, NodeKind::Labels { entries }
        if *entries == [BlockId(1), BlockId(2)]))
    );
    assert_eq!(
        f.nodes()
            .iter()
            .enumerate()
            .filter(|(i, _)| matches!(f.operation(NodeId(*i)), Some(Op::Barrier(_))))
            .count(),
        2
    );
    assert!(
        !f.nodes()
            .iter()
            .any(|n| matches!(n.kind, NodeKind::Loop { .. }))
    );
    Ok(())
}

#[test]
fn verifier_rejects_detached_effect_wrong_owner_and_missing_latch()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    let barrier = f
        .provenance
        .statement(Site::Inst(BlockId(2), 0))
        .ok_or("barrier")?;
    let block = f.nodes[barrier.0].parent.ok_or("block")?;
    f.nodes[barrier.0].parent = Some(f.root);
    assert!(DecompVerifier::verify(&f).is_err());
    f.nodes[barrier.0].parent = Some(block);
    f.nodes[block.0].children.remove(0);
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("dropped effect")
            .contains("effect")
    );
    f.nodes[block.0].children.insert(0, barrier);
    let region = f.nodes[block.0].parent.ok_or("loop")?;
    let NodeKind::Loop { latches, .. } = &mut f.nodes[region.0].kind else {
        panic!("expected loop")
    };
    latches.pop();
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("latch")
            .contains("latch")
    );
    Ok(())
}

#[test]
fn verifier_rejects_edge_target_arity_parallel_order_width_and_stale_proof()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(
        LOOP,
        PseudoOptions {
            strict: true,
            ..Default::default()
        },
    )?;
    let site = Site::Term(BlockId(2));
    assert_eq!(
        f.provenance.disposition(site),
        Some(PlanDisposition::PreservedFallback)
    );
    let latch = f.provenance.statement(site).ok_or("latch")?;
    fn edge(f: &mut DecompFunc, latch: NodeId) -> &mut DecompEdge {
        let NodeKind::Transfer { edges, .. } = &mut f.nodes[latch.0].kind else {
            panic!("transfer")
        };
        &mut edges[0]
    }
    edge(&mut f, latch).target = BlockId(3);
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("target")
            .contains("target")
    );
    edge(&mut f, latch).target = BlockId(1);
    let binding = edge(&mut f, latch).bindings.pop().ok_or("binding")?;
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("arity")
            .contains("arity")
    );
    edge(&mut f, latch).bindings.push(binding);
    edge(&mut f, latch).bindings.swap(0, 1);
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("parallel")
            .contains("parallel")
    );
    edge(&mut f, latch).bindings.swap(0, 1);
    f.expressions[binding.argument.0].width = Width::B64;
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("width")
            .contains("width")
    );
    f.expressions[binding.argument.0].width = Width::B32;
    let mut subject = f.subject.clone();
    subject.entry.context = ContextId(1);
    f.proof = Some(ProofAnnotation {
        subject,
        authority: ProofAuthority::default(),
        note: "stale".into(),
    });
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("proof")
            .contains("proof subject")
    );
    Ok(())
}

fn stamp(f: &mut DecompFunc, site: Site, disposition: PlanDisposition) {
    f.provenance
        .sites
        .get_mut(&site)
        .expect("fixture site")
        .disposition = disposition;
}

fn rejected(f: &DecompFunc, reason: &str) {
    let error = DecompVerifier::verify(f).expect_err(reason);
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

#[test]
fn matching_elision_tags_cannot_hide_a_device_write_or_transfer()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(
        "fn @output(%x: bv32) -> () { entry: device_write[3, bv32] %x\n ret }",
        PseudoOptions::default(),
    )?;
    assert!(!f.strict());
    let write = Site::Inst(BlockId(0), 0);
    let transfer = Site::Term(BlockId(0));
    for disposition in [
        PlanDisposition::Elided(ElisionReason::DeadRegister),
        PlanDisposition::Summarized(SummaryKind::Frame),
        PlanDisposition::Elided(ElisionReason::FrameAlignment),
    ] {
        stamp(&mut f, transfer, disposition);
        stamp(&mut f, write, disposition);
        rejected(&f, "observable effect");
        stamp(&mut f, write, PlanDisposition::Printed);
        rejected(&f, "observable transfer");
    }
    for term in [
        "trap_exit[2]",
        "call 0:bv32, 0x2000:bv64, next\nnext: ret",
        "indirect_jump 0:bv32, 0x2000:bv64",
    ] {
        let mut f = fixture(
            &format!("fn @exit() -> () {{ entry: {term} }}"),
            PseudoOptions::default(),
        )?;
        stamp(
            &mut f,
            transfer,
            PlanDisposition::Elided(ElisionReason::FrameAlignment),
        );
        rejected(&f, "observable transfer");
    }
    Ok(())
}

#[test]
fn unrelated_folds_and_summaries_cannot_suppress_effects_or_calls()
-> Result<(), Box<dyn std::error::Error>> {
    let source = "fn @effects(%x: bv32) -> () {
        entry:
            barrier[1]
            device_write[3, bv32] %x
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }";
    let block = BlockId(0);
    let unrelated = Site::Term(BlockId(1));
    for effect in [
        Site::Inst(block, 0),
        Site::Inst(block, 1),
        Site::Term(block),
    ] {
        let mut f = fixture(source, PseudoOptions::default())?;
        // Rebuild both directions so an unrelated fold cannot be rejected
        // merely because the provenance links for its target are absent.
        f.provenance = ProvenanceMap::build(f.body(), f.nodes(), |site| {
            if site == effect {
                PlanDisposition::FoldedInto(unrelated)
            } else {
                f.provenance.disposition(site).expect("site")
            }
        });
        rejected(&f, "unwitnessed fold");
        for kind in [
            SummaryKind::RetainedState,
            SummaryKind::StructuredTransfer,
            SummaryKind::ReturnJoin,
            SummaryKind::FpStatusUpdate,
        ] {
            stamp(&mut f, effect, PlanDisposition::Summarized(kind));
            rejected(&f, "unwitnessed summary");
        }
    }
    Ok(())
}

#[test]
fn pure_folds_require_the_selected_consumer() -> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(
        "fn @choose(%x: bv32) -> bv32 {
        entry:
            %y: bv32 = add %x, 1:bv32
            barrier[1]
            ret %y
        }",
        PseudoOptions::default(),
    )?;
    let def = Site::Inst(BlockId(0), 0);
    assert_eq!(
        f.provenance.disposition(def),
        Some(PlanDisposition::FoldedInto(Site::Term(BlockId(0))))
    );
    DecompVerifier::verify(&f)?;
    f.provenance = ProvenanceMap::build(f.body(), f.nodes(), |site| {
        if site == def {
            PlanDisposition::FoldedInto(Site::Inst(BlockId(0), 1))
        } else {
            PlanDisposition::Printed
        }
    });
    rejected(&f, "unwitnessed fold");
    Ok(())
}

#[test]
fn only_the_plan_proved_trap_edge_can_discharge_effects() -> Result<(), Box<dyn std::error::Error>>
{
    let mut f = fixture_in_frame(
        "fn @aligned() -> () {
        entry:
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 24:bv64
            %low: bv4 = extract[0, bv4] %slot
            %aligned: bv1 = eq %low, 0:bv4
            br_if %aligned, store, bad
        bad:
            trap_exit[2]
        store:
            write_mem[bv32, le, align=1] %slot, 0:bv32
            trap_exit[5]
        }",
        PseudoOptions::default(),
        FrameContract::AbiPrivateLocals,
    )?;
    let guard = Site::Term(BlockId(0));
    let proof = PlanDisposition::Elided(ElisionReason::FrameAlignment);
    for site in [guard, Site::Term(BlockId(1))] {
        assert_eq!(f.provenance.disposition(site), Some(proof));
    }
    DecompVerifier::verify(&f)?;
    // The other arm also ends in a trap, but is the success edge.
    stamp(&mut f, Site::Term(BlockId(2)), proof);
    rejected(&f, "observable transfer");
    stamp(&mut f, Site::Term(BlockId(2)), PlanDisposition::Printed);
    stamp(&mut f, guard, PlanDisposition::Printed);
    rejected(&f, "observable effect");
    Ok(())
}

#[test]
fn verifier_rejects_foreign_subjects_and_invalid_site_coordinates()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    f.subject.body_id = fixture("fn @other() -> () { entry: ret }", PseudoOptions::default())?
        .body()
        .id();
    rejected(&f, "canonical body");
    f.subject.body_id = f.body().id();
    f.subject.entry.context = ContextId(1);
    rejected(&f, "canonical body");
    f.subject.entry = f.body().address();
    let id = f
        .provenance
        .statement(Site::Inst(BlockId(2), 0))
        .ok_or("effect")?;
    assert!(matches!(f.operation(id), Some(Op::Barrier(_))));
    for (b, i) in [(BlockId(2), 1), (BlockId(9), 0)] {
        let NodeKind::Statement { block, index, .. } = &mut f.nodes[id.0].kind else {
            panic!("statement")
        };
        *block = b;
        *index = i;
        assert!(f.operation(id).is_none());
        rejected(&f, "provenance owner");
    }
    Ok(())
}

#[test]
fn verifier_rejects_extra_ledger_keys_and_bad_dispositions()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    let site = Site::Term(BlockId(0));
    let outside = Site::Term(BlockId(5));
    let statement = f.provenance.statement(site).ok_or("jump")?;
    f.provenance.sites.insert(
        outside,
        provenance::Accounting {
            statement,
            disposition: PlanDisposition::Printed,
            nodes: vec![statement],
        },
    );
    rejected(&f, "ledger");
    f.provenance.sites.remove(&outside);
    let unused = ValueId(u32::MAX);
    f.provenance.values.insert(unused, vec![statement]);
    rejected(&f, "ledger");
    f.provenance.values.remove(&unused);
    let wrong_pc = Address {
        context: ContextId(1),
        ..ENTRY
    };
    f.provenance.pcs.insert(wrong_pc, vec![statement]);
    rejected(&f, "PC ledger");
    f.provenance.pcs.remove(&wrong_pc);
    f.provenance.origins.push(NodeOrigins::default());
    rejected(&f, "ledger");
    f.provenance.origins.pop();
    for target in [site, outside, Site::Inst(BlockId(0), 0)] {
        stamp(&mut f, site, PlanDisposition::FoldedInto(target));
        rejected(&f, "fold target");
    }
    stamp(
        &mut f,
        site,
        PlanDisposition::InlineGuard {
            trap_block: BlockId(5),
        },
    );
    rejected(&f, "guard target");
    Ok(())
}

#[test]
fn verifier_rejects_one_sided_links_even_with_all_keys_present()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    let site = Site::Term(BlockId(0));
    let statement = f.provenance.statement(site).ok_or("jump")?;
    let block = f.nodes[statement.0].parent.ok_or("owner")?;
    f.provenance.origins[block.0].sites.clear();
    rejected(&f, "asymmetric");
    f.provenance.origins[block.0].sites.push(site);
    let value = f.body().function().params[0].id;
    let removed = f
        .provenance
        .values
        .get_mut(&value)
        .ok_or("value")?
        .pop()
        .ok_or("use")?;
    rejected(&f, "asymmetric");
    f.provenance
        .values
        .get_mut(&value)
        .ok_or("value")?
        .push(removed);
    // Keep the reverse link count unchanged, but redirect it to the root.
    let ids = f.provenance.pcs.get_mut(&ENTRY).ok_or("PC")?;
    assert_eq!(ids[0], block);
    ids[0] = f.root;
    rejected(&f, "asymmetric");
    Ok(())
}

#[test]
fn inline_guard_includes_the_fault_snapshot_and_callback() -> Result<(), Box<dyn std::error::Error>>
{
    let f = fixture(
        "fn @guard(%bad: bv1, %sticky: bv1) -> () {
        entry: br_if %bad, fault, success
        fault:
            write_reg[17, bv1] %sticky
            trap[2]
            trap_exit[2]
        success: ret
        }",
        PseudoOptions::default(),
    )?;
    let site = Site::Term(BlockId(0));
    let map = f.provenance();
    assert_eq!(
        map.disposition(site),
        Some(PlanDisposition::InlineGuard {
            trap_block: BlockId(1)
        })
    );
    let guard = map.statement(site).ok_or("guard")?;
    let sticky = f.body().function().params[1].id;
    for id in [guard, f.nodes[guard.0].parent.ok_or("guard block")?] {
        let origins = map.origins(id).ok_or("origin")?;
        for source in [
            Site::Inst(BlockId(1), 0),
            Site::Inst(BlockId(1), 1),
            Site::Term(BlockId(1)),
        ] {
            assert!(origins.sites.contains(&source));
            assert!(map.for_site(source).contains(&id));
        }
        assert!(map.for_value(sticky).contains(&id));
        assert!(
            map.for_pc(Address {
                pc: ENTRY.pc + 1,
                ..ENTRY
            })
            .contains(&id)
        );
        assert!(!origins.sites.contains(&Site::Term(BlockId(2))));
    }
    Ok(())
}

#[test]
fn non_operand_folds_reach_the_final_transfer_and_its_block()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(
        "fn @chain() -> () { entry: jump middle\nmiddle: jump end\nend: ret }",
        PseudoOptions::default(),
    )?;
    let [a, b, c] = [0, 1, 2].map(|n| Site::Term(BlockId(n)));
    f.provenance = ProvenanceMap::build(f.body(), f.nodes(), |site| {
        if site == a {
            PlanDisposition::FoldedInto(b)
        } else if site == b {
            PlanDisposition::FoldedInto(c)
        } else {
            PlanDisposition::Printed
        }
    });
    // The map still projects a transitive non-operand chain, but invented
    // jump folds have no witness in the original plan.
    rejected(&f, "unwitnessed fold");
    let map = f.provenance();
    let end = map.statement(c).ok_or("end")?;
    for id in [end, f.nodes[end.0].parent.ok_or("end block")?] {
        assert_eq!(map.origins(id).ok_or("origin")?.sites, [a, b, c]);
        assert!(map.for_site(a).contains(&id));
        assert!(map.for_pc(ENTRY).contains(&id));
    }
    Ok(())
}

#[test]
fn direct_decompile_rejects_static_supplements_and_unbound_proofs()
-> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::{
        project::Project,
        snapshot::{CodeSnapshot, PlacementBinding, SnapshotLiftPolicy, discover_snapshot},
    };
    let target = arch_common::MachineTarget::GBA;
    let placement = PlacementBinding::new(0x0300_0000, 2, ContextId(1), target)?;
    let snapshot = CodeSnapshot::new(
        placement,
        [0x70, 0x47].as_slice(), // Thumb bx lr
        SnapshotLiftPolicy::default_for(target),
    )?;
    let limits = Limits::default();
    let entry = placement.start_address();
    let lifted = discover_snapshot(&snapshot, entry, limits, &arch_gba::Gba)?;
    let request = DecompRequest::Frozen(&lifted);
    let module = PreparedModule::canonical_entry(lifted.discovery(), entry)?;
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = module.analyze(target.abi(), 100_000, frame, &[])?;
    let (isa, abi_name) = target.identity();
    let mut input = Input {
        module: "generated",
        isa,
        abi_name,
        abi: target.abi(),
        image: Image {
            origin: "frozen",
            digest: None,
            mappings: &[],
            readonly: &[],
            readonly_contract: ReadonlyContract::Supplied,
            placement: ir_index::ImagePlacement::Unmapped,
        },
        discovery: lifted.discovery(),
        view: IrView::Canonical,
        functions: &module,
        provenance: &module,
        analysis: &analysis,
        memory: lifted.body().observation().memory(),
        frame,
        limits,
        supplements: Supplements::default(),
    };
    let opts = PseudoOptions::default();
    let clean = decompile(&input, request, &opts)?;
    assert_eq!(clean.subject().source, DecompSource::Frozen(snapshot.key()));
    let image = DecompRequest::Image {
        entry,
        target,
        discipline: LiftDiscipline::Numeric,
    };
    input.image.digest = Some("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
    input.image.placement = ir_index::ImagePlacement::Cartridge {
        load_base: 0x0800_0000,
    };
    let projected = Discovery::single(Arc::clone(lifted.body()));
    for discovery in [lifted.discovery(), &projected] {
        input.discovery = discovery;
        assert!(
            decompile(&input, image, &opts)
                .expect_err("relabelled snapshot")
                .to_string()
                .contains("snapshot owner")
        );
    }
    input.discovery = lifted.discovery();
    input.image.digest = None;
    input.image.placement = ir_index::ImagePlacement::Unmapped;
    input.view = IrView::Unconditional;
    assert!(
        decompile(&input, request, &opts)
            .expect_err("view")
            .to_string()
            .contains("canonical subject")
    );
    input.view = IrView::Canonical;
    let proofs = BTreeMap::new();
    let annotated = PseudoOptions {
        proofs: Some(&proofs),
        ..opts
    };
    assert!(
        decompile(&input, request, &annotated)
            .expect_err("proofs")
            .to_string()
            .contains("subject-bound")
    );

    let project = Project {
        manifest: serde_json::from_value(serde_json::json!({
            "version": 1, "sha1": "a".repeat(40), "isa": isa, "abi": abi_name,
        }))?,
        entries: Default::default(),
        targets: vec![],
        annotations: Default::default(),
        receipt_package: None,
        contracts: Default::default(),
        linked_libraries: vec![],
    };
    let contracts = ["static contract".to_string()];
    let declarations = [ir_index::EntryIdentity {
        entry: entry.into(),
        sha1: "a".repeat(40),
    }];
    for taint in [
        Supplements {
            project: Some(&project),
            ..Default::default()
        },
        Supplements {
            declared_contracts: &contracts,
            ..Default::default()
        },
        Supplements {
            register_declarations: &declarations,
            ..Default::default()
        },
    ] {
        input.supplements = taint;
        assert!(
            decompile(&input, request, &opts)
                .expect_err("static evidence")
                .to_string()
                .contains("frozen subject")
        );
    }
    Ok(())
}

#[test]
fn descriptive_notes_disclose_source_and_incomplete_authority()
-> Result<(), Box<dyn std::error::Error>> {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    let valid = ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new());
    let mut note = |authority| -> Result<String, EditError> {
        f.annotate_proof(ProofAnnotation {
            subject: f.subject().clone(),
            authority,
            note: "same claim".into(),
        })?;
        Ok(f.render())
    };
    let sat = note(valid.clone())?;
    assert!(sat.contains("[source=sat-smt]"));
    for (authority, tag) in [
        (
            ProofAuthority {
                source: ProofSource::External,
                ..valid.clone()
            },
            "source=external",
        ),
        (
            ProofAuthority {
                validity: ProofValidity::Unverified,
                ..valid.clone()
            },
            "unverified",
        ),
        (
            ProofAuthority {
                completeness: ProofCompleteness::Unknown,
                ..valid
            },
            "completeness=unknown",
        ),
        (
            ProofAuthority::default(),
            "source=unknown; unverified; completeness=unknown",
        ),
    ] {
        let rendered = note(authority)?;
        assert_ne!(rendered, sat);
        assert!(rendered.contains(tag), "{rendered}");
    }
    Ok(())
}
