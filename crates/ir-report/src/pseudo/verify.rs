//! Independent checks at the borrowed plan -> owned arena boundary.
#[path = "schedule/check.rs"]
mod check;
pub(super) use check::LayoutWitness;
use std::collections::{BTreeMap, HashSet};

use ir_analysis::region::{RegionParent, RegionTree};
use ir_core::{
    ast::{Binding, BlockId, Function, Inst, Op, Operand, Term, ValueId},
    provenance::Site,
};

use super::{
    DecompEdge, DecompFunc, DecompNode, DecompSource, ElisionReason, ExprId, ExprKind, NodeId,
    NodeKind, NodeOrigins, PlanDisposition, SummaryKind, TransferKind, lower::inputs,
    plan::PseudoPlan,
};

/// Private trust boundary: the checked plan owns the liveness and frame
/// analysis behind `Elided`/`Frame`, the call observation behind
/// `RetainedState` and the layout proof behind `ReturnJoin`. The verifier
/// checks their exact site/disposition, not those underlying analyses. Never
/// construct these witnesses from a document, an editor or a proof annotation.
#[derive(Debug)]
pub struct PlanWitnesses {
    pub(super) view: ir_analysis::view::IrView,
    pub(super) frame: ir_analysis::frame::FrameContract,
    /// Descriptive only: no constants, branches or receipts can be applied.
    pub(super) fallback_run: Option<Box<super::ProofAuthority>>,
    memory: ir_core::MemoryContract,
    context: ir_analysis::body::AnalysisContext,
    target: arch_common::MachineTarget,
    source: DecompSource,
    limits: ir_analysis::discover::Limits,
    layout: LayoutWitness,
    // These lift assumptions are not fields of ObservationContract.
    readonly_contract: crate::dossier::ReadonlyContract,
    assume_aligned_loads: bool,
    mxcsr: ir_index::MxcsrAssumption,
    proved_traps: BTreeMap<BlockId, (BlockId, PlanDisposition)>,
    implicit: BTreeMap<Site, PlanDisposition>,
}

impl PlanWitnesses {
    pub(super) fn capture(
        plan: &PseudoPlan<'_>,
        subject: &super::DecompSubject,
        layout: LayoutWitness,
    ) -> Self {
        use PlanDisposition::{FoldedInto, InlineGuard, Summarized};
        let input = plan.input;
        let mut result = Self {
            view: input.view,
            frame: input.frame,
            fallback_run: plan.annotations.fallback_run.map(|a| Box::new(a.clone())),
            memory: input.memory,
            context: subject.context,
            target: subject.target,
            source: subject.source.clone(),
            limits: subject.limits,
            layout,
            readonly_contract: input.image.readonly_contract,
            assume_aligned_loads: input.supplements.assume_aligned_loads,
            mxcsr: input.supplements.assume_default_mxcsr,
            proved_traps: BTreeMap::new(),
            implicit: BTreeMap::new(),
        };
        for (n, rows) in plan.statements.iter().enumerate() {
            let block = BlockId(n as u32);
            let term = Site::Term(block);
            if let Some((kind, trap, _, _)) = plan.guards[n] {
                if kind.proved() {
                    result
                        .proved_traps
                        .insert(trap.block, (block, plan.terms[n]));
                } else {
                    result.implicit.insert(
                        term,
                        InlineGuard {
                            trap_block: trap.block,
                        },
                    );
                    result
                        .implicit
                        .insert(Site::Term(trap.block), FoldedInto(term));
                }
            }
            if matches!(plan.terms[n], PlanDisposition::Elided(_)) {
                result.implicit.insert(term, plan.terms[n]);
            }
            // These are the exact transfer summaries of the verified layout,
            // not permission to summarize another transfer of the same kind.
            if let d @ Summarized(SummaryKind::StructuredTransfer | SummaryKind::ReturnJoin) =
                plan.terms[n]
            {
                result.implicit.insert(term, d);
            }
            for (index, row) in rows.iter().enumerate() {
                let site = Site::Inst(block, index);
                if matches!(row.disposition, PlanDisposition::Elided(_)) {
                    result.implicit.insert(site, row.disposition);
                }
                if let Summarized(
                    SummaryKind::Frame | SummaryKind::FpStatusUpdate | SummaryKind::RetainedState,
                ) = row.disposition
                {
                    result.implicit.insert(site, row.disposition);
                }
                let FoldedInto(target) = row.disposition else {
                    continue;
                };
                if direct_fold(plan.body, row.inst, target) {
                    continue;
                }
                // A rendered operand may be an alias, dispatch load, or call
                // result. Bind that use to the plan's actual selected result.
                let inst = row.inst;
                if plan.folded_assignments.contains(&site)
                    && matches!(inst.op, Op::WriteReg(..))
                    && target == term
                    || (inst.op.is_total_pure()
                        || matches!(inst.op, Op::ReadReg(..) | Op::ReadMem(_)))
                        && inst.results.first().is_some_and(|binding| {
                            plan.folded.contains_key(&binding.id)
                                && plan
                                    .uses
                                    .get(&binding.id)
                                    .is_some_and(|&(user, _)| user == target)
                        })
                {
                    result.implicit.insert(site, row.disposition);
                }
            }
        }
        result
    }
}

#[cfg(test)]
#[test]
fn forged_proved_trap_cannot_discharge_a_host_callback() -> Result<(), Box<dyn std::error::Error>> {
    use super::{PseudoOptions, tests::fixture_in_frame};
    let mut f = fixture_in_frame(
        "fn @checked(%ok: bv1) -> () {
         entry: br_if %ok, done, fault
         fault: trap[2]
             trap_exit[2]
         done: ret
        }",
        PseudoOptions::default(),
        ir_analysis::frame::FrameContract::AbiPrivateLocals,
    )?;
    let guard = BlockId(0);
    let trap = BlockId(1);
    assert_eq!(
        f.provenance.disposition(Site::Term(guard)),
        Some(PlanDisposition::InlineGuard { trap_block: trap })
    );
    let disposition = PlanDisposition::Elided(ElisionReason::FrameAlignment);
    // Forge even the internal site witnesses so only the effect check can
    // distinguish this exit from a genuinely dischargeable bare trap.
    f.witnesses.proved_traps.insert(trap, (guard, disposition));
    for site in [Site::Term(guard), Site::Inst(trap, 0), Site::Term(trap)] {
        f.provenance.sites.get_mut(&site).ok_or("site")?.disposition = disposition;
        f.witnesses.implicit.insert(site, disposition);
    }
    assert!(
        DecompVerifier::verify(&f)
            .expect_err("effectful trap")
            .contains("invalid proved trap")
    );
    Ok(())
}

fn direct_fold(body: &Function, inst: &Inst, target: Site) -> bool {
    if !inst.op.is_total_pure() {
        return false;
    }
    let Some(result) = inst.results.first() else {
        return false;
    };
    let value = Operand::Value(result.id);
    match target {
        Site::Inst(block, index) => body
            .blocks
            .get(block.0 as usize)
            .and_then(|b| b.insts.get(index))
            .is_some_and(|user| user.args.contains(&value)),
        Site::Term(block) => body.blocks.get(block.0 as usize).is_some_and(|b| {
            let mut used = false;
            b.term.visit_operands(|arg| used |= *arg == value);
            used
        }),
    }
}

/// The plan verifies its own layout and accounting on construction. This
/// verifier checks the *owned* representation against the immutable source,
/// not a count or flag supplied by the lowerer.
pub struct DecompVerifier;

impl DecompVerifier {
    pub fn verify(function: &DecompFunc) -> Result<(), String> {
        let tree = RegionTree::build(function.body().function())?;
        Self::verify_with_regions(function, &tree, function.subject.target.abi())?;
        // An external audit also checks symmetric forgeries: a well-formed
        // bidirectional index is not evidence that these nodes share a PC.
        // On initial lowering the projection has just been built once.
        let expected = super::ProvenanceMap::build(function.body(), function.nodes(), |site| {
            function
                .provenance
                .disposition(site)
                .expect("verified ledger")
        });
        if expected.origins != function.provenance.origins {
            return Err("fabricated or missing provenance link".into());
        }
        Ok(())
    }

    pub(super) fn verify_with_regions(
        function: &DecompFunc,
        tree: &RegionTree,
        abi: &arch_common::Abi<'_>,
    ) -> Result<(), String> {
        let owner = function.body();
        if owner.id() != function.subject.body_id
            || owner.address() != function.subject.entry
            || owner.is_snapshot_bound()
                != matches!(function.subject.source, DecompSource::Frozen(_))
        {
            return Err("canonical body mismatch".into());
        }
        let policy = &function.witnesses;
        let subject = &function.subject;
        if owner.observation().memory() != policy.memory
            || subject.context != policy.context
            || subject.target != policy.target
            || subject.source != policy.source
            || subject.limits != policy.limits
            || subject.readonly_contract != policy.readonly_contract
            || subject.assume_aligned_loads != policy.assume_aligned_loads
            || subject.mxcsr != policy.mxcsr
        {
            return Err("canonical observation or lift policy mismatch".into());
        }
        if function
            .proof
            .as_ref()
            .is_some_and(|proof| proof.subject != function.subject)
        {
            return Err("proof subject mismatch".into());
        }
        if let Some(facts) = function.facts.as_deref()
            && (function.strict
                || facts.subject_entry != Some(function.subject.entry)
                || facts.body_id != Some(owner.id())
                || !facts.authority.is_verified_sat())
        {
            return Err("proof subject mismatch".into());
        }
        if let super::ProofStatus::Disproven(witness) = &function.status {
            if !witness.replay(function) {
                return Err("counterexample does not replay".into());
            }
        } else if function.status != super::ProofStatus::for_report(
            function.facts.as_deref(), policy.fallback_run.as_deref(),
        ) {
            return Err("unwitnessed proof status".into());
        }
        let mut values = HashSet::with_capacity(owner.verified().binding_count());
        for expr in &function.expressions {
            match &expr.kind {
                ExprKind::Literal(bits) => {
                    if bits.width() != expr.width {
                        return Err("literal width mismatch".into());
                    }
                }
                ExprKind::Value { id, definition } => {
                    if !values.insert(*id)
                        || !owner
                            .verified()
                            .value_def(*id)
                            .is_some_and(|def| def.site == *definition && def.width == expr.width)
                    {
                        return Err(format!("invalid definition or width for {id:?}"));
                    }
                }
            }
        }
        if values.len() != owner.verified().binding_count() {
            return Err("missing SSA definitions".into());
        }
        verify_provenance(function, &values)?;
        let body = owner.function();
        let mut seen = vec![false; function.nodes.len()];
        let mut blocks = vec![false; body.blocks.len()];
        if function.blocks.len() != body.blocks.len()
            || function.predecessors.len() != body.blocks.len()
        {
            return Err("missing block index".into());
        }
        let mut cursors = vec![0; body.blocks.len()];
        for (n, original) in body.blocks.iter().enumerate() {
            for edge in original.term.edges() {
                let i = edge.block.0 as usize;
                if function.predecessors[i].get(cursors[i]) != Some(&BlockId(n as u32)) {
                    return Err("invalid predecessor edge".into());
                }
                cursors[i] += 1;
            }
        }
        if cursors
            .iter()
            .zip(&function.predecessors)
            .any(|(&n, pred)| n != pred.len())
        {
            return Err("extra predecessor edge".into());
        }
        let root = claim(function, &mut seen, function.root, None)?;
        let NodeKind::Function { parameters, .. } = &root.kind else {
            return Err("invalid root".into());
        };
        bindings(function, parameters, &body.params)?;
        let mut pending = vec![(function.root, None)];
        while let Some((parent, region)) = pending.pop() {
            let children = match region {
                None => &tree.root_loops,
                Some(header) => &tree.loops[&header].children,
            };
            let mut expected = children.iter();
            for &id in &function.nodes[parent.0].children {
                let node = claim(function, &mut seen, id, Some(parent))?;
                match &node.kind {
                    NodeKind::Loop { .. } | NodeKind::Labels { .. } => {
                        let &key = expected.next().ok_or("extra loop region")?;
                        let expected = &tree.loops[&key];
                        let valid = match &node.kind {
                            NodeKind::Loop { header, latches } => {
                                !expected.irreducible
                                    && *header == key
                                    && *latches == expected.latches
                            }
                            NodeKind::Labels { entries } => {
                                expected.irreducible && *entries == expected.headers
                            }
                            NodeKind::Function { .. }
                            | NodeKind::Block { .. }
                            | NodeKind::Statement { .. }
                            | NodeKind::Transfer { .. } => false,
                        };
                        if !valid {
                            return Err("loop entry or latch ownership mismatch".into());
                        }
                        pending.push((id, Some(key)));
                    }
                    NodeKind::Block { block, parameters } => {
                        let visited = blocks.get_mut(block.0 as usize).ok_or("unknown block")?;
                        if std::mem::replace(visited, true) {
                            return Err("duplicate block ownership".into());
                        }
                        if function.block(*block) != Some(id) {
                            return Err("invalid block index".into());
                        }
                        let enclosing = match tree.parents.get(block) {
                            Some(RegionParent::Loop(header)) => Some(*header),
                            Some(RegionParent::Acyclic(_)) | None => None,
                        };
                        if region != enclosing {
                            return Err("block escaped its loop region".into());
                        }
                        bindings(function, parameters, &body.blocks[block.0 as usize].params)?;
                        verify_block(function, &mut seen, id, *block)?;
                    }
                    NodeKind::Function { .. }
                    | NodeKind::Statement { .. }
                    | NodeKind::Transfer { .. } => return Err("invalid region child".into()),
                }
            }
            if expected.next().is_some() {
                return Err("missing loop region".into());
            }
        }
        if !seen.into_iter().all(|v| v) || !blocks.into_iter().all(|v| v) {
            return Err("detached node or missing block".into());
        }
        check::schedule(function, &policy.layout, abi)
    }

    /// Check the cut against the full schedule. Selection counts every site
    /// in an omitted block, even a site already elided on independent evidence.
    pub fn verify_zoom(zoom: &super::Zoom<'_>) -> Result<(), String> {
        Self::verify(zoom.function())?;
        check::selection(zoom)
    }
}

// Both directions are sorted sets. Reverse membership plus equal link counts
// proves equality without building a second copy of the complete index.
fn symmetric<'a, K: Ord + 'a>(
    origins: &[NodeOrigins],
    keys: fn(&NodeOrigins) -> &[K],
    rows: impl Iterator<Item = (&'a K, &'a [NodeId])>,
) -> bool {
    let mut links = 0;
    for origin in origins {
        let entries = keys(origin);
        if !entries.is_sorted_by(|a, b| a < b) {
            return false;
        }
        links += entries.len();
    }
    for (key, ids) in rows {
        if ids.is_empty()
            || ids.len() > links
            || !ids.is_sorted_by(|a, b| a < b)
            || !ids.iter().all(|id| {
                origins
                    .get(id.0)
                    .is_some_and(|o| keys(o).binary_search(key).is_ok())
            })
        {
            return false;
        }
        links -= ids.len();
    }
    links == 0
}

fn verify_provenance(f: &DecompFunc, values: &HashSet<ValueId>) -> Result<(), String> {
    let map = &f.provenance;
    let blocks = &f.body().function().blocks;
    let count: usize = blocks.iter().map(|b| b.insts.len() + 1).sum();
    if map.origins.len() != f.nodes.len()
        || map.sites.len() != count
        || map.values.len() != values.len()
        || !map.values.keys().all(|v| values.contains(v))
    {
        return Err("provenance ledger mismatch".into());
    }
    let mut pcs = HashSet::with_capacity(map.pcs.len());
    for (&site, row) in &map.sites {
        if f.node(row.statement).and_then(DecompNode::site) != Some(site)
            || row.nodes.binary_search(&row.statement).is_err()
        {
            return Err(format!("invalid provenance owner at {site:?}"));
        }
        if let PlanDisposition::FoldedInto(target) = row.disposition
            && (target == site || !map.sites.contains_key(&target))
        {
            return Err(format!("invalid fold target at {site:?}"));
        }
        if let PlanDisposition::InlineGuard { trap_block } = row.disposition
            && trap_block.0 as usize >= blocks.len()
        {
            return Err(format!("invalid guard target at {site:?}"));
        }
        if let Some(bundle) = f.body().lookup_provenance(site) {
            for source in bundle.iter() {
                pcs.insert(source.address);
                if map.origins[row.statement.0]
                    .pcs
                    .binary_search(&source.address)
                    .is_err()
                {
                    return Err(format!("missing original PC at {site:?}"));
                }
            }
        }
    }
    if pcs.len() != map.pcs.len() || !map.pcs.keys().all(|pc| pcs.contains(pc)) {
        return Err("provenance PC ledger mismatch".into());
    }
    if !symmetric(
        &map.origins,
        |o| &o.sites,
        map.sites.iter().map(|(s, row)| (s, row.nodes.as_slice())),
    ) || !symmetric(
        &map.origins,
        |o| &o.values,
        map.values.iter().map(|(v, ids)| (v, ids.as_slice())),
    ) || !symmetric(
        &map.origins,
        |o| &o.pcs,
        map.pcs.iter().map(|(pc, ids)| (pc, ids.as_slice())),
    ) {
        return Err("asymmetric provenance index".into());
    }
    Ok(())
}

fn claim<'a>(
    f: &'a DecompFunc,
    seen: &mut [bool],
    id: NodeId,
    parent: Option<NodeId>,
) -> Result<&'a DecompNode, String> {
    let node = f.node(id).ok_or("invalid node reference")?;
    if node.parent != parent || std::mem::replace(&mut seen[id.0], true) {
        return Err(format!("invalid ownership for {id:?}"));
    }
    Ok(node)
}

fn bindings(f: &DecompFunc, ids: &[ExprId], expected: &[Binding]) -> Result<(), String> {
    if ids.len() != expected.len()
        || !ids.iter().zip(expected).all(|(&id, b)| {
            f.expression(id)
                .is_some_and(|expr| expr.value() == Some(b.id) && expr.width == b.width)
        })
    {
        return Err("definition arity, identity, or width mismatch".into());
    }
    Ok(())
}

fn operand(f: &DecompFunc, id: ExprId, expected: &Operand) -> bool {
    f.expression(id).is_some_and(|expression| match expected {
        Operand::Value(value) => expression.value() == Some(*value),
        Operand::Imm(bits) => {
            matches!(&expression.kind, ExprKind::Literal(actual) if actual == bits)
        }
    })
}

fn proved_trap(f: &DecompFunc, block: BlockId) -> Option<PlanDisposition> {
    let &(guard, disposition) = f.witnesses.proved_traps.get(&block)?;
    let guard_site = Site::Term(guard);
    let transfer = f.node(f.provenance.statement(guard_site)?)?;
    let original = &f.body().function().blocks[block.0 as usize];
    (matches!(original.term, Term::TrapExit(_))
        && original.insts.iter().all(|i| i.op.is_total_pure())
        && matches!(
            disposition,
            PlanDisposition::Elided(
                ElisionReason::DominatedControlGuard
                    | ElisionReason::DominatedAlignmentGuard
                    | ElisionReason::FrameAlignment
            )
        )
        && matches!(&transfer.kind, NodeKind::Transfer { kind: TransferKind::Guard, edges, .. }
            if edges.iter().any(|e| e.target == block))
        && f.provenance.disposition(guard_site) == Some(disposition)
        && f.provenance.disposition(Site::Term(block)) == Some(disposition))
    .then_some(disposition)
}

fn verify_block(
    f: &DecompFunc,
    seen: &mut [bool],
    parent: NodeId,
    block: BlockId,
) -> Result<(), String> {
    let original = &f.body().function().blocks[block.0 as usize];
    let children = &f.nodes[parent.0].children;
    let proved = proved_trap(f, block);
    if proved.is_none() && f.witnesses.proved_traps.contains_key(&block) {
        return Err(format!(
            "invalid proved trap or observable effect at {block:?}"
        ));
    }
    if children.len() != original.insts.len() + 1 {
        return Err(format!(
            "missing or duplicated instruction/effect at {block:?}"
        ));
    }
    for (index, &id) in children.iter().enumerate() {
        let node = claim(f, seen, id, Some(parent))?;
        let site = if index == original.insts.len() {
            Site::Term(block)
        } else {
            Site::Inst(block, index)
        };
        if !node.children.is_empty()
            || node.site() != Some(site)
            || f.provenance.statement(site) != Some(id)
        {
            return Err(format!("missing, reordered, or unaccounted site {site:?}"));
        }
        let disposition = f
            .provenance
            .disposition(site)
            .ok_or("missing disposition")?;
        if f.strict && disposition != PlanDisposition::PreservedFallback {
            return Err(format!("strict site was elided at {site:?}"));
        }
        if let PlanDisposition::FoldedInto(target) = disposition {
            let direct = original
                .insts
                .get(index)
                .is_some_and(|inst| direct_fold(f.body().function(), inst, target));
            if (!direct && f.witnesses.implicit.get(&site) != Some(&disposition))
                || !f
                    .provenance
                    .statement(target)
                    .is_some_and(|user| f.provenance.for_site(site).binary_search(&user).is_ok())
            {
                return Err(format!("unwitnessed fold at {site:?}"));
            }
        }
        let hidden = matches!(
            disposition,
            PlanDisposition::Elided(_) | PlanDisposition::Summarized(SummaryKind::Frame)
        ) && proved != Some(disposition);
        match &node.kind {
            NodeKind::Statement {
                results, operands, ..
            } => {
                let inst = &original.insts[index];
                bindings(f, results, &inst.results)?;
                if operands.len() != inst.args.len()
                    || !operands
                        .iter()
                        .zip(&inst.args)
                        .all(|(&id, arg)| operand(f, id, arg))
                {
                    return Err(format!("operand mismatch at {site:?}"));
                }
                if hidden
                    && matches!(
                        inst.op,
                        Op::Fp(_)
                            | Op::Observe(_)
                            | Op::Havoc(_)
                            | Op::Trap(_)
                            | Op::Barrier(_)
                            | Op::DeviceRead(..)
                            | Op::DeviceWrite(..)
                    )
                {
                    return Err(format!("observable effect elided at {site:?}"));
                }
            }
            NodeKind::Transfer {
                kind,
                operands,
                edges,
                ..
            } => {
                if hidden
                    && matches!(
                        original.term,
                        Term::TrapExit(_)
                            | Term::Call { .. }
                            | Term::Return(_)
                            | Term::IndirectJump { .. }
                    )
                {
                    return Err(format!("observable transfer elided at {site:?}"));
                }
                verify_transfer(f, &original.term, *kind, operands, edges)?;
            }
            NodeKind::Function { .. }
            | NodeKind::Loop { .. }
            | NodeKind::Labels { .. }
            | NodeKind::Block { .. } => return Err("non-site in block".into()),
        }
        if matches!(
            disposition,
            PlanDisposition::Summarized(_) | PlanDisposition::InlineGuard { .. }
        ) && f.witnesses.implicit.get(&site) != Some(&disposition)
        {
            return Err(format!("unwitnessed summary or guard at {site:?}"));
        }
        if matches!(disposition, PlanDisposition::Elided(_))
            && f.witnesses.implicit.get(&site) != Some(&disposition)
        {
            return Err(format!("unwitnessed elision at {site:?}"));
        }
    }
    Ok(())
}

fn verify_transfer(
    f: &DecompFunc,
    term: &Term,
    kind: TransferKind,
    operands: &[ExprId],
    edges: &[DecompEdge],
) -> Result<(), String> {
    let matches_term = match term {
        Term::Jump(_) => kind == TransferKind::Jump,
        Term::BranchIf { .. } => matches!(
            kind,
            TransferKind::Branch
                | TransferKind::Guard
                | TransferKind::If { .. }
                | TransferKind::While { .. }
                | TransferKind::DoWhile { .. }
                | TransferKind::Case { .. }
        ),
        Term::Call { .. } => kind == TransferKind::Call,
        Term::IndirectJump { .. } => kind == TransferKind::IndirectJump,
        Term::Return(_) => kind == TransferKind::Return,
        Term::TrapExit(reason) => kind == TransferKind::TrapExit(*reason),
    };
    let mut args = inputs(term);
    if !matches_term
        || !operands
            .iter()
            .all(|&id| args.next().is_some_and(|arg| operand(f, id, arg)))
        || args.next().is_some()
    {
        return Err("transfer or operand mismatch".into());
    }
    let mut outgoing = term.edges();
    for edge in edges {
        let original = outgoing.next().ok_or("extra edge")?;
        if edge.target != original.block {
            return Err("wrong edge target".into());
        }
        let params = &f.body().function().blocks[edge.target.0 as usize].params;
        if edge.bindings.len() != params.len() || edge.bindings.len() != original.args.len() {
            return Err("edge arity mismatch".into());
        }
        for ((bind, param), arg) in edge.bindings.iter().zip(params).zip(&original.args) {
            if bind.parameter != param.id
                || !operand(f, bind.argument, arg)
                || f.expression(bind.argument)
                    .is_none_or(|expr| expr.width != param.width)
            {
                return Err("invalid parallel binding".into());
            }
        }
    }
    if outgoing.next().is_some() {
        return Err("missing outgoing edge".into());
    }
    Ok(())
}
