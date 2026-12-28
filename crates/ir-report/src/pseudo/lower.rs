//! Freeze the already-accounted plan. No opcode matching, effect recovery,
//! or structuring heuristics live here.
use std::{
    collections::{BTreeMap, HashMap},
    io,
    sync::Arc,
};

use ir_analysis::{
    body::{AnalysisContext, BodyOrigin, BodyView, CanonicalBody},
    region::{RegionParent, RegionTree},
    view::IrView,
};
use ir_core::{
    ast::{Binding, BlockId, Operand, Term, ValueId},
    provenance::Site,
    verified::DefSite,
};
use ir_index::ImagePlacement;

use super::{
    DecompEdge, DecompExpr, DecompFunc, DecompNode, DecompRequest, DecompSource, DecompSubject,
    DecompVerifier, ExprId, ExprKind, NodeId, NodeKind, ParallelBind, ProvenanceMap, PseudoOptions,
    ReadonlyContract, TransferKind, calls,
    plan::{PseudoPlan, Step},
    render, render_pseudo_inner,
    schedule::DisplayProgram,
    verify::PlanWitnesses,
};
use crate::dossier::Input;

/// Lower a canonical report entry. The function, provenance, and discovery
/// must project the very same owner. In particular a raw table (even one with
/// identical IR bytes) cannot be promoted to an admitted inspection subject.
pub fn decompile(
    input: &Input<'_>,
    request: DecompRequest<'_>,
    opts: &PseudoOptions<'_>,
) -> io::Result<DecompFunc> {
    let entry = request.entry();
    let owner = input
        .discovery
        .bodies
        .get(&entry)
        .ok_or_else(|| io::Error::other("missing canonical entry"))?;
    if input.view != IrView::Canonical
        || (input.isa, input.abi.name) != request.target().identity()
        || input.abi_name != input.abi.name
        || owner.address() != entry
        || owner.origin() != BodyOrigin::Decoded
        || input.memory != owner.observation().memory()
        || input.functions.body_id(&entry) != Some(owner.id())
        || input.provenance.body_id(&entry) != Some(owner.id())
        || !input
            .functions
            .get(&entry)
            .is_some_and(|f| std::ptr::eq(f, owner.function()))
        || !input
            .provenance
            .get(&entry)
            .is_some_and(|p| std::ptr::eq(p, owner.provenance()))
    {
        return Err(io::Error::other("canonical subject or projection mismatch"));
    }
    if opts.window.is_some() || opts.proofs.is_some() {
        return Err(io::Error::other(
            "apply zoom and subject-bound annotations to the verified AST",
        ));
    }
    let source = match request {
        DecompRequest::Image { .. } if owner.is_snapshot_bound() => {
            return Err(io::Error::other("snapshot owner requires a frozen request"));
        }
        DecompRequest::Image { discipline, .. } => DecompSource::Image {
            digest: input
                .image
                .digest
                .ok_or_else(|| io::Error::other("missing image digest"))?
                .to_owned(),
            placement: input.image.placement,
            discipline,
        },
        DecompRequest::Frozen(snapshot) => {
            if !std::ptr::eq(input.discovery, snapshot.discovery())
                || !Arc::ptr_eq(owner, snapshot.body())
                || input.supplements.assume_aligned_loads
                    != snapshot.snapshot().policy().aligned_loads
                || matches!(
                    input.supplements.assume_default_mxcsr,
                    ir_index::MxcsrAssumption::DefaultControlsAtOpSites
                ) != snapshot.snapshot().policy().default_mxcsr
                || input.supplements.index.is_some()
                || input.supplements.project.is_some()
                || !input.supplements.declared_contracts.is_empty()
                || input.supplements.register_admission.is_some()
                || !input.supplements.register_declarations.is_empty()
                || input.image.placement != ImagePlacement::Unmapped
                || input.image.digest.is_some()
                || input.image.readonly_contract != ReadonlyContract::Supplied
                || !input.image.readonly.is_empty()
                || !input.image.mappings.is_empty()
            {
                return Err(io::Error::other(
                    "frozen subject cannot import a static image or index",
                ));
            }
            DecompSource::Frozen(snapshot.snapshot().key())
        }
    };
    let mut source = Some(source);
    let mut result = None;
    let mut preamble = Vec::new();
    render_pseudo_inner(
        &mut preamble,
        input,
        opts,
        None,
        Some(entry),
        |out, plan| {
            let prefix = String::from_utf8(std::mem::take(out)).map_err(io::Error::other)?;
            let source = source
                .take()
                .ok_or_else(|| io::Error::other("duplicate selected entry"))?;
            result = Some(lower(plan, owner, request.target(), source, prefix)?);
            Ok(())
        },
    )?;
    result.ok_or_else(|| io::Error::other("entry excluded by report roots"))
}

/// Operand order excluding outgoing edges, whose RHSs belong to their own
/// parallel transfers (two arms may even target the very same block).
pub(super) fn inputs(term: &Term) -> impl Iterator<Item = &Operand> {
    let (prefix, returns): (_, &[Operand]) = match term {
        Term::Jump(_) | Term::TrapExit(_) => ([None, None], &[]),
        Term::BranchIf { cond, .. } => ([Some(cond), None], &[]),
        Term::Call {
            context, target, ..
        }
        | Term::IndirectJump { context, target } => ([Some(context), Some(target)], &[]),
        Term::Return(values) => ([None, None], values),
    };
    prefix.into_iter().flatten().chain(returns)
}

fn transfers(plan: &PseudoPlan<'_>) -> Vec<TransferKind> {
    let mut kinds: Vec<_> = plan
        .body
        .blocks
        .iter()
        .enumerate()
        .map(|(n, block)| match block.term {
            Term::Jump(_) => TransferKind::Jump,
            // A proved guard in a return join has no standalone layout step.
            Term::BranchIf { .. } if plan.guards[n].is_some() => TransferKind::Guard,
            Term::BranchIf { .. } => TransferKind::Branch,
            Term::Call { .. } => TransferKind::Call,
            Term::IndirectJump { .. } => TransferKind::IndirectJump,
            Term::Return(_) => TransferKind::Return,
            Term::TrapExit(reason) => TransferKind::TrapExit(reason),
        })
        .collect();
    for &step in &plan.layout {
        match step {
            Step::If(n, inverted) => kinds[n] = TransferKind::If { inverted },
            Step::While(n, inverted) => kinds[n] = TransferKind::While { inverted },
            Step::DoWhile(n, inverted, _) | Step::LoopTest(n, inverted) => {
                kinds[n] = TransferKind::DoWhile { inverted }
            }
            Step::Case(n, (context, key)) => kinds[n] = TransferKind::Case { context, key },
            Step::Block(..)
            | Step::Label(..)
            | Step::Instructions(..)
            | Step::Term(..)
            | Step::Guard(..)
            | Step::Call(..)
            | Step::Linear { .. }
            | Step::Preheader(..)
            | Step::Bind(..)
            | Step::Goto(..)
            | Step::Join(_)
            | Step::ElseIf
            | Step::Else
            | Step::Close
            | Step::Switch(..)
            | Step::Default
            | Step::Break
            | Step::Do
            | Step::Loop
            | Step::Backedge
            | Step::Continue => {}
        }
    }
    kinds
}

struct Expressions {
    arena: Vec<DecompExpr>,
    ids: HashMap<ValueId, ExprId>,
}

impl Expressions {
    fn new(owner: &CanonicalBody) -> Self {
        let count = owner.verified().binding_count();
        let mut exprs = Self {
            arena: Vec::with_capacity(count),
            ids: HashMap::with_capacity(count),
        };
        let mut define = |binding: &Binding, definition| {
            let id = binding.id;
            exprs.ids.insert(id, ExprId(exprs.arena.len()));
            exprs.arena.push(DecompExpr {
                width: binding.width,
                kind: ExprKind::Value { id, definition },
            });
        };
        for param in &owner.function().params {
            define(param, DefSite::FunctionParam);
        }
        for (n, b) in owner.function().blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            for param in &b.params {
                define(param, DefSite::BlockParam(block));
            }
            for (inst, statement) in b.insts.iter().enumerate() {
                for result in &statement.results {
                    define(result, DefSite::InstResult { block, inst });
                }
            }
        }
        exprs
    }

    fn bindings(&self, bindings: &[Binding]) -> Vec<ExprId> {
        bindings
            .iter()
            .map(|binding| self.ids[&binding.id])
            .collect()
    }

    fn operand(&mut self, operand: &Operand) -> ExprId {
        match operand {
            Operand::Value(id) => self.ids[id],
            Operand::Imm(bits) => {
                let id = ExprId(self.arena.len());
                self.arena.push(DecompExpr {
                    width: bits.width(),
                    kind: ExprKind::Literal(bits.clone()),
                });
                id
            }
        }
    }
}

fn child(nodes: &mut Vec<DecompNode>, parent: NodeId, kind: NodeKind) -> NodeId {
    let id = NodeId(nodes.len());
    nodes[parent.0].children.push(id);
    nodes.push(DecompNode {
        parent: Some(parent),
        children: Vec::new(),
        kind,
    });
    id
}

/// Projection of a prepared report. This API never grants image or snapshot
/// admission; the subject records both the input and rewritten body identities.
pub fn decompile_report(
    input: &Input<'_>,
    entry: ir_core::provenance::Address,
    opts: &PseudoOptions<'_>,
    overlay: Option<&dyn super::PresentationOverlay>,
) -> io::Result<DecompFunc> {
    if opts.window.is_some() {
        return Err(io::Error::other("zoom the completed AST"));
    }
    let mut result = None;
    render_pseudo_inner(
        &mut Vec::new(),
        input,
        opts,
        overlay,
        Some(entry),
        |out, plan| {
            let prefix = String::from_utf8(std::mem::take(out)).map_err(io::Error::other)?;
            result = Some(prepared(plan, prefix)?);
            Ok(())
        },
    )?;
    result.ok_or_else(|| io::Error::other("missing selected report body"))
}

pub(super) fn prepared(plan: &PseudoPlan<'_>, prefix: String) -> io::Result<DecompFunc> {
    let input = plan.input;
    let entry = plan.entry;
    let owner = input
        .functions
        .owner(&entry)
        .ok_or_else(|| io::Error::other("AST requires a prepared body projection"))?;
    if owner.address() != entry
        || owner.is_snapshot_bound()
        || !std::ptr::eq(plan.body, owner.function())
        || !input
            .provenance
            .owner(&entry)
            .is_some_and(|p| Arc::ptr_eq(p, owner))
    {
        return Err(io::Error::other(
            "mismatched or frozen prepared report owner",
        ));
    }
    report(plan, owner, prefix, None)
}

/// The text-only API also accepts detached L1 tables. They have no owner to
/// borrow, and must never be promoted into an image or snapshot request.
fn listing_owner<'a>(
    plan: &'a PseudoPlan<'_>,
) -> io::Result<std::borrow::Cow<'a, Arc<CanonicalBody>>> {
    let input = plan.input;
    if let Some(owner) = input.functions.owner(&plan.entry)
        && owner.address() == plan.entry
        && !owner.is_snapshot_bound()
        && std::ptr::eq(plan.body, owner.function())
        && owner.observation().memory() == input.memory
        && input
            .provenance
            .owner(&plan.entry)
            .is_some_and(|p| Arc::ptr_eq(p, owner))
    {
        return Ok(std::borrow::Cow::Borrowed(owner));
    }
    let observation =
        ir_passes::ObservationContract::canonical(input.memory, ir_passes::HostBus::GenericBus);
    let verified = ir_passes::VerifiedBody::new(
        plan.body.clone(),
        plan.annotations.provenance.cloned().unwrap_or_default(),
        &observation,
    )
    .map_err(io::Error::other)?;
    Ok(std::borrow::Cow::Owned(Arc::new(
        CanonicalBody::standalone(plan.entry, verified),
    )))
}

pub(super) fn listing(plan: &PseudoPlan<'_>) -> io::Result<DecompFunc> {
    let owner = listing_owner(plan)?;
    // Raw tables may deliberately use a nonstandard register bank with the
    // same ABI name. Check this ephemeral listing against that exact bank.
    let detached = matches!(owner, std::borrow::Cow::Owned(_));
    report(
        plan,
        &owner,
        String::new(),
        detached.then_some(plan.input.abi),
    )
}

/// Standalone L1 has a verified body and accounting, but no image target.
/// Its layout remains private; only machine-bound functions can be retained.
pub(super) fn standalone(
    plan: &PseudoPlan<'_>,
) -> io::Result<super::ast::Arena<(), super::verify::LayoutWitness>> {
    let owner = listing_owner(plan)?;
    arena(
        plan,
        &owner,
        regions(plan)?.as_ref(),
        String::new(),
        |layout| ((), layout),
    )
}

fn report(
    plan: &PseudoPlan<'_>,
    owner: &Arc<CanonicalBody>,
    prefix: String,
    detached_abi: Option<&arch_common::Abi<'_>>,
) -> io::Result<DecompFunc> {
    use arch_common::MachineTarget as Target;
    let input = plan.input;
    let entry = plan.entry;
    let target = [
        Target::X86_SYSV,
        Target::X86_WIN64,
        Target::GBA,
        Target::MIPS_O32,
    ]
    .into_iter()
    .find(|machine| {
        machine.identity() == (input.isa, input.abi.name) && input.abi_name == input.abi.name
    })
    .ok_or_else(|| io::Error::other("unknown or mismatched report ISA/ABI"))?;
    let source = DecompSource::Report {
        digest: input.image.digest.map(str::to_owned),
        placement: input.image.placement,
        original: input.discovery.bodies.get(&entry).map(|body| body.id()),
    };
    lower_with_abi(
        plan,
        owner,
        target,
        source,
        prefix,
        detached_abi.unwrap_or_else(|| target.abi()),
    )
}

pub(super) fn lower(
    plan: &PseudoPlan<'_>,
    owner: &Arc<CanonicalBody>,
    target: arch_common::MachineTarget,
    source: DecompSource,
    preamble: String,
) -> io::Result<DecompFunc> {
    lower_with_abi(plan, owner, target, source, preamble, target.abi())
}

fn lower_with_abi(
    plan: &PseudoPlan<'_>,
    owner: &Arc<CanonicalBody>,
    target: arch_common::MachineTarget,
    source: DecompSource,
    preamble: String,
    abi: &arch_common::Abi<'_>,
) -> io::Result<DecompFunc> {
    let input = plan.input;
    let context = AnalysisContext::from_image(
        input.abi,
        input.frame,
        owner.observation(),
        (!plan.image.is_empty()).then_some(plan.image),
        if input.view == IrView::Canonical {
            BodyView::Canonical
        } else {
            BodyView::Rewritten
        },
    );
    let subject = DecompSubject {
        entry: plan.entry,
        target,
        body_id: owner.id(),
        context,
        source,
        limits: input.limits,
        readonly_contract: input.image.readonly_contract,
        assume_aligned_loads: input.supplements.assume_aligned_loads,
        mxcsr: input.supplements.assume_default_mxcsr,
    };
    let tree = regions(plan)?;
    let function = arena(plan, owner, &tree, preamble, |layout| {
        let witnesses = PlanWitnesses::capture(plan, &subject, layout);
        (subject, witnesses)
    })?;
    DecompVerifier::verify_with_regions(&function, &tree, abi).map_err(io::Error::other)?;
    Ok(function)
}

fn regions<'a>(plan: &'a PseudoPlan<'_>) -> io::Result<std::borrow::Cow<'a, RegionTree>> {
    use std::borrow::Cow;
    match plan.regions.as_ref() {
        Some(tree) => Ok(Cow::Borrowed(tree)),
        None => RegionTree::build(plan.body)
            .map(Cow::Owned)
            .map_err(io::Error::other),
    }
}

fn arena<S, W>(
    plan: &PseudoPlan<'_>,
    owner: &Arc<CanonicalBody>,
    tree: &RegionTree,
    preamble: String,
    bind: impl FnOnce(super::verify::LayoutWitness) -> (S, W),
) -> io::Result<super::ast::Arena<S, W>> {
    let input = plan.input;
    let body = plan.body;
    let mut expressions = Expressions::new(owner);
    let root = NodeId(0);
    let mut nodes = vec![DecompNode {
        parent: None,
        children: Vec::new(),
        kind: NodeKind::Function {
            name: calls::display_name(input, plan.overlay, plan.entry, !plan.opts.strict)
                .into_owned(),
            comment: None,
            parameters: expressions.bindings(&body.params),
        },
    }];
    // Use the analysis crate's SCC partition, including all latches, rather
    // than inferring ownership from indentation or the renderer's choice of
    // a single-latch while/do spelling. Unreachable labels remain at root.
    let mut regions = BTreeMap::new();
    let mut pending: Vec<_> = tree
        .root_loops
        .iter()
        .rev()
        .map(|&header| (root, header))
        .collect();
    while let Some((parent, header)) = pending.pop() {
        let region = &tree.loops[&header];
        let kind = if region.irreducible {
            NodeKind::Labels {
                entries: region.headers.clone(),
            }
        } else {
            NodeKind::Loop {
                header,
                latches: region.latches.clone(),
            }
        };
        let id = child(&mut nodes, parent, kind);
        regions.insert(header, id);
        pending.extend(region.children.iter().rev().map(|&inner| (id, inner)));
    }
    let mut blocks = Vec::with_capacity(body.blocks.len());
    for (n, (b, kind)) in body.blocks.iter().zip(transfers(plan)).enumerate() {
        let block = BlockId(n as u32);
        let parent = match tree.parents.get(&block) {
            Some(RegionParent::Loop(header)) => regions[header],
            Some(RegionParent::Acyclic(_)) | None => root,
        };
        let id = child(
            &mut nodes,
            parent,
            NodeKind::Block {
                block,
                parameters: expressions.bindings(&b.params),
            },
        );
        blocks.push(id);
        nodes[id.0].children.reserve_exact(b.insts.len() + 1);
        for (index, row) in plan.statements[n].iter().enumerate() {
            child(
                &mut nodes,
                id,
                NodeKind::Statement {
                    block,
                    index,
                    results: expressions.bindings(&row.inst.results),
                    operands: row
                        .inst
                        .args
                        .iter()
                        .map(|arg| expressions.operand(arg))
                        .collect(),
                },
            );
        }
        let operands = inputs(&b.term)
            .map(|arg| expressions.operand(arg))
            .collect();
        let edges = b
            .term
            .edges()
            .map(|edge| {
                let params = &body.blocks[edge.block.0 as usize].params;
                let bindings = edge
                    .args
                    .iter()
                    .zip(params)
                    .map(|(arg, param)| ParallelBind {
                        parameter: param.id,
                        argument: expressions.operand(arg),
                    })
                    .collect();
                DecompEdge {
                    target: edge.block,
                    bindings,
                }
            })
            .collect();
        child(
            &mut nodes,
            id,
            NodeKind::Transfer {
                block,
                kind,
                operands,
                edges,
            },
        );
    }
    let provenance = ProvenanceMap::build(owner, &nodes, |site| match site {
        Site::Inst(b, j) => plan.statements[b.0 as usize][j].disposition,
        Site::Term(b) => plan.terms[b.0 as usize],
    });
    let diagnostics: Vec<_> = input
        .discovery
        .graph
        .diagnostics
        .iter()
        .filter(|d| {
            input
                .supplements
                .report_roots
                .is_none_or(|roots| roots.contains(&d.function))
        })
        .cloned()
        .collect();
    let facts = if plan.opts.strict {
        None
    } else {
        plan.sat_proofs()
    };
    let (display, layout) = DisplayProgram::compile(
        plan,
        &provenance,
        &nodes,
        &expressions.arena,
        &expressions.ids,
        &diagnostics,
    )
    .map_err(io::Error::other)?;
    let (subject, witnesses) = bind(layout);
    Ok(super::ast::Arena {
        owner: Arc::clone(owner),
        subject,
        nodes,
        expressions: expressions.arena,
        root,
        provenance,
        display,
        witnesses,
        diagnostics,
        type_notice: input.supplements.type_notice.map(Into::into),
        strict: plan.opts.strict,
        proof: None,
        revision: 0,
        presentation: Default::default(),
        status: super::ProofStatus::from_facts(facts),
        facts: facts.map(|facts| Box::new(facts.clone())),
        blocks,
        predecessors: plan
            .cfg
            .pred
            .iter()
            .map(|pred| pred.iter().map(|&n| BlockId(n as u32)).collect())
            .collect(),
        preamble,
        metadata: render::Metadata::capture(plan, &expressions.ids)?,
    })
}
