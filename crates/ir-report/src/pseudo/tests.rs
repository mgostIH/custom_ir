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
    let frame = FrameContract::StrictFlatMemory;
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
        None,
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
    let legacy = render_pseudo_to_string(&input, &opts, None)?;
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
