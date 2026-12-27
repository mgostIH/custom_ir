//! Independent checks at the borrowed plan -> owned arena boundary.
use std::collections::HashSet;

use ir_analysis::region::{RegionParent, RegionTree};
use ir_core::{
    ast::{Binding, BlockId, Op, Operand, Term},
    provenance::Site,
};

use super::{
    DecompEdge, DecompFunc, DecompNode, ElisionReason, ExprId, ExprKind, NodeId, NodeKind,
    PlanDisposition, SummaryKind, TransferKind, lower::inputs,
};

/// The plan verifies its own layout and accounting on construction. This
/// verifier checks the *owned* representation against the immutable source,
/// not a count or flag supplied by the lowerer.
pub struct DecompVerifier;

impl DecompVerifier {
    pub fn verify(function: &DecompFunc) -> Result<(), String> {
        let tree = RegionTree::build(function.body().function())?;
        Self::verify_with_regions(function, &tree)
    }

    pub(super) fn verify_with_regions(
        function: &DecompFunc,
        tree: &RegionTree,
    ) -> Result<(), String> {
        let owner = function.body();
        if owner.id() != function.subject.body_id || owner.address() != function.subject.entry {
            return Err("canonical body mismatch".into());
        }
        if function
            .proof
            .as_ref()
            .is_some_and(|proof| proof.subject != function.subject)
        {
            return Err("proof subject mismatch".into());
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
        let body = owner.function();
        let mut seen = vec![false; function.nodes.len()];
        let mut blocks = vec![false; body.blocks.len()];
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
        Ok(())
    }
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

fn verify_block(
    f: &DecompFunc,
    seen: &mut [bool],
    parent: NodeId,
    block: BlockId,
) -> Result<(), String> {
    let original = &f.body().function().blocks[block.0 as usize];
    let children = &f.nodes[parent.0].children;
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
                // The plan can discharge an entire unreachable trap arm. Its
                // terminator must carry the same guard evidence as the site.
                let proved_trap = matches!(
                    disposition,
                    PlanDisposition::Elided(
                        ElisionReason::DominatedControlGuard
                            | ElisionReason::DominatedAlignmentGuard
                            | ElisionReason::FrameAlignment
                    )
                ) && f.provenance.disposition(Site::Term(block))
                    == Some(disposition);
                if !proved_trap
                    && matches!(
                        disposition,
                        PlanDisposition::Elided(_)
                            | PlanDisposition::Summarized(SummaryKind::Frame)
                    )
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
            } => verify_transfer(f, &original.term, *kind, operands, edges)?,
            NodeKind::Function { .. }
            | NodeKind::Loop { .. }
            | NodeKind::Labels { .. }
            | NodeKind::Block { .. } => return Err("non-site in block".into()),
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
