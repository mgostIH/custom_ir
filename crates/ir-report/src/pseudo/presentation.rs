//! A presentation revision never mutates the selected L1, its proofs, or its
//! control-flow graph. Detailed projections spell out all effects and transfers,
//! including sites hidden by the compact plan. No substitution into rendered text.
use super::{
    DecompEdge, DecompFunc, EditError, ExprId, ExprKind, NodeId, NodeKind, TransferKind, Zoom,
    render::{note_text, simple_identifier},
};
use ir_core::{
    ast::{BlockId, ValueId, Width},
    provenance::Site,
    verified::DefSite,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DisplayHint {
    Type(String),
    Field(String),
    Enum(String),
}

impl DisplayHint {
    pub fn text(&self) -> &str {
        match self {
            Self::Type(s) | Self::Field(s) | Self::Enum(s) => s,
        }
    }
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Type(_) => "type",
            Self::Field(_) => "field",
            Self::Enum(_) => "enum",
        }
    }
}

/// The minimum refresh needed for a change. Only presentation changes are
/// accepted in place. Proof and image refreshes consume a new, checked plan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Invalidation {
    Layout,
    Recovery,
    Accounting,
    PreparedBody,
    SemanticSubject,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Refresh {
    pub invalidate: Invalidation,
    pub nodes: BTreeSet<NodeId>,
}

#[derive(Debug, Default)]
pub(super) struct Presentation {
    // Root edits live on the function node. Track their ownership separately:
    // an unrelated live edit must not pin a stale header over a fresh overlay.
    pub name_edited: bool,
    pub comment_edited: bool,
    pub names: BTreeMap<ExprId, String>,
    pub hints: BTreeMap<ExprId, DisplayHint>,
    pub comments: BTreeMap<NodeId, String>,
    pub expanded: BTreeSet<ExprId>,
    pub collapsed: BTreeSet<NodeId>,
    pub inverted: BTreeSet<NodeId>,
}
impl Presentation {
    pub fn body_is_empty(&self) -> bool {
        self.names.is_empty()
            && self.hints.is_empty()
            && self.comments.is_empty()
            && self.expanded.is_empty()
            && self.collapsed.is_empty()
            && self.inverted.is_empty()
    }
}

fn toggle<T: Ord + Copy>(set: &mut BTreeSet<T>, id: T) {
    if !set.remove(&id) {
        set.insert(id);
    }
}

impl DecompFunc {
    /// Install a newly verified plan, never facts supplied by an editor or
    /// a serialized proof note. Arena edits survive only an identical subject
    /// and layout discipline. A changed CFG invalidates every old node ID.
    pub fn refresh(&mut self, mut next: DecompFunc) -> Refresh {
        let old = &self.subject;
        let new = &next.subject;
        let invalidate = if old.entry != new.entry
            || old.target != new.target
            || old.source != new.source
            || old.context != new.context
            || old.limits != new.limits
            || old.readonly_contract != new.readonly_contract
            || old.assume_aligned_loads != new.assume_aligned_loads
            || old.mxcsr != new.mxcsr
        {
            Invalidation::SemanticSubject
        } else if old.body_id != new.body_id || self.strict != next.strict {
            Invalidation::PreparedBody
        } else if self.facts != next.facts {
            Invalidation::Accounting
        } else {
            Invalidation::Layout
        };
        let mut nodes = BTreeSet::new();
        if matches!(
            invalidate,
            Invalidation::SemanticSubject | Invalidation::PreparedBody
        ) {
            nodes.extend(next.walk().map(|(id, _)| id));
        } else {
            if invalidate == Invalidation::Accounting {
                let previous = self.facts.as_deref();
                let current = next.facts.as_deref();
                for facts in [previous, current].into_iter().flatten() {
                    let changed = facts.constants.keys().copied().filter(|v| {
                        previous.and_then(|f| f.constants.get(v))
                            != current.and_then(|f| f.constants.get(v))
                    });
                    nodes.extend(self.dependents(changed));
                    for note in &facts.site_receipts {
                        let site = Site::Term(note.call_block);
                        nodes.extend(self.provenance.for_site(site));
                        nodes.extend(next.provenance.for_site(site));
                    }
                }
                for (&site, row) in &next.provenance.sites {
                    if self.provenance.disposition(site) != Some(row.disposition) {
                        nodes.extend(&row.nodes);
                        nodes.extend(self.provenance.for_site(site));
                    }
                }
            }
            nodes.insert(next.root);
            // A replayed counterexample belongs to this semantic subject, not
            // to the current proof search or to a presentation revision.
            if matches!(self.status, super::ProofStatus::Disproven(_)) {
                next.status = std::mem::take(&mut self.status);
            }
            if self.revision != 0 {
                let NodeKind::Function { name, comment, .. } = &mut self.nodes[self.root.0].kind
                else {
                    unreachable!()
                };
                let NodeKind::Function {
                    name: new_name,
                    comment: new_comment,
                    ..
                } = &mut next.nodes[next.root.0].kind
                else {
                    unreachable!()
                };
                if self.presentation.name_edited {
                    *new_name = std::mem::take(name);
                }
                if self.presentation.comment_edited {
                    *new_comment = comment.take();
                }
                next.presentation = std::mem::take(&mut self.presentation);
                next.proof = self.proof.take();
                next.revision = self.revision + 1;
            }
        }
        *self = next;
        Refresh { invalidate, nodes }
    }

    pub fn expression_name(&self, id: ExprId) -> Option<&str> {
        self.presentation.names.get(&id).map(String::as_str)
    }
    pub fn display_hint(&self, id: ExprId) -> Option<&DisplayHint> {
        self.presentation.hints.get(&id)
    }
    pub fn expanded(&self, id: ExprId) -> bool {
        self.presentation.expanded.contains(&id)
    }
    pub fn collapsed(&self, id: NodeId) -> bool {
        self.presentation.collapsed.contains(&id)
    }
    pub fn inverted(&self, id: NodeId) -> bool {
        self.presentation.inverted.contains(&id)
    }
    pub fn node_comment(&self, id: NodeId) -> Option<&str> {
        if id == self.root {
            self.comment()
        } else {
            self.presentation.comments.get(&id).map(String::as_str)
        }
    }

    pub fn set_node_comment(
        &mut self,
        id: NodeId,
        comment: Option<String>,
    ) -> Result<(), EditError> {
        self.node(id).ok_or(EditError::UnknownNode)?;
        if id == self.root {
            self.set_comment(comment);
            return Ok(());
        }
        if self.node_comment(id) != comment.as_deref() {
            if let Some(text) = comment {
                self.presentation.comments.insert(id, text);
            } else {
                self.presentation.comments.remove(&id);
            }
            self.revision += 1;
        }
        Ok(())
    }

    pub fn rename_expression(
        &mut self,
        id: ExprId,
        name: impl Into<String>,
    ) -> Result<Refresh, EditError> {
        let value = self
            .expression(id)
            .and_then(|e| e.value())
            .ok_or(EditError::InvalidExpression)?;
        let name = name.into();
        if !simple_identifier(&name)
            || self
                .presentation
                .names
                .iter()
                .any(|(&other, n)| other != id && n == &name)
        {
            return Err(EditError::InvalidName);
        }
        if self.expression_name(id) != Some(&name) {
            self.presentation.names.insert(id, name);
            self.revision += 1;
        }
        Ok(Refresh {
            invalidate: Invalidation::Layout,
            nodes: self.provenance.for_value(value).iter().copied().collect(),
        })
    }

    /// Follow every dependent expression and block argument, including uses
    /// introduced by a fold. The visited set also bounds cyclic phi chains.
    pub fn dependents(&self, values: impl IntoIterator<Item = ValueId>) -> BTreeSet<NodeId> {
        let mut pending: Vec<_> = values.into_iter().collect();
        let mut visited = BTreeSet::new();
        let mut affected = BTreeSet::new();
        while let Some(value) = pending.pop() {
            if !visited.insert(value) {
                continue;
            }
            for &id in self.provenance.for_value(value) {
                affected.insert(id);
                match &self.nodes[id.0].kind {
                    NodeKind::Statement {
                        results, operands, ..
                    } if operands
                        .iter()
                        .any(|e| self.expressions[e.0].value() == Some(value)) =>
                    {
                        pending
                            .extend(results.iter().filter_map(|e| self.expressions[e.0].value()));
                    }
                    NodeKind::Transfer { edges, .. } => {
                        pending.extend(edges.iter().flat_map(|edge| &edge.bindings).filter_map(
                            |b| {
                                (self.expressions[b.argument.0].value() == Some(value))
                                    .then_some(b.parameter)
                            },
                        ));
                    }
                    NodeKind::Function { .. }
                    | NodeKind::Loop { .. }
                    | NodeKind::Labels { .. }
                    | NodeKind::Block { .. }
                    | NodeKind::Statement { .. } => {}
                }
            }
        }
        affected
    }

    pub fn set_display_hint(
        &mut self,
        id: ExprId,
        hint: Option<DisplayHint>,
    ) -> Result<Refresh, EditError> {
        let value = self
            .expression(id)
            .and_then(|e| e.value())
            .ok_or(EditError::InvalidExpression)?;
        if hint
            .as_ref()
            .is_some_and(|h| h.text().trim().is_empty() || h.text().chars().any(char::is_control))
        {
            return Err(EditError::InvalidHint);
        }
        let mut nodes = BTreeSet::new();
        if self.display_hint(id) != hint.as_ref() {
            if let Some(hint) = hint {
                self.presentation.hints.insert(id, hint);
            } else {
                self.presentation.hints.remove(&id);
            }
            self.revision += 1;
            nodes = self.dependents([value]);
        }
        Ok(Refresh {
            invalidate: Invalidation::Recovery,
            nodes,
        })
    }

    /// Expansion never copies a read, trap or other effect into its use site.
    pub fn toggle_expansion(&mut self, id: ExprId) -> Result<(), EditError> {
        let Some(ExprKind::Value {
            definition: DefSite::InstResult { block, inst },
            ..
        }) = self.expression(id).map(|e| &e.kind)
        else {
            return Err(EditError::InvalidExpression);
        };
        let instruction = &self.body().function().blocks[block.0 as usize].insts[*inst];
        if !instruction.op.is_total_pure() || instruction.results.len() != 1 {
            return Err(EditError::InvalidExpression);
        }
        toggle(&mut self.presentation.expanded, id);
        self.revision += 1;
        Ok(())
    }

    pub fn toggle_collapse(&mut self, id: NodeId) -> Result<(), EditError> {
        if !matches!(
            self.node(id).ok_or(EditError::UnknownNode)?.kind,
            NodeKind::Loop { .. } | NodeKind::Labels { .. } | NodeKind::Block { .. }
        ) {
            return Err(EditError::NotARegion);
        }
        toggle(&mut self.presentation.collapsed, id);
        self.revision += 1;
        Ok(())
    }

    /// Display `!condition` and exchange the *entire* then/else edges together.
    /// Never exchange the binding vectors alone or mutate the semantic order.
    pub fn invert_conditional(&mut self, id: NodeId) -> Result<(), EditError> {
        let NodeKind::Transfer {
            kind: TransferKind::If { .. } | TransferKind::Branch,
            operands,
            edges,
            ..
        } = &self.node(id).ok_or(EditError::UnknownNode)?.kind
        else {
            return Err(EditError::NotAConditional);
        };
        if edges.len() != 2
            || operands.len() != 1
            || self.expressions[operands[0].0].width != Width::B1
        {
            return Err(EditError::NotAConditional);
        }
        toggle(&mut self.presentation.inverted, id);
        self.revision += 1;
        Ok(())
    }

    pub(super) fn visible_blocks(&self) -> BTreeSet<BlockId> {
        let mut visible = BTreeSet::new();
        let mut stack = vec![self.root];
        while let Some(id) = stack.pop() {
            if self.collapsed(id) {
                continue;
            }
            let node = &self.nodes[id.0];
            if let NodeKind::Block { block, .. } = node.kind {
                visible.insert(block);
            } else {
                stack.extend_from_slice(&node.children);
            }
        }
        visible
    }

    fn write_expr(&self, out: &mut String, id: ExprId, expand: bool) -> fmt::Result {
        let expr = &self.expressions[id.0];
        match &expr.kind {
            ExprKind::Literal(bits) => write!(out, "{bits}:bv{}", expr.width.bits())?,
            ExprKind::Value {
                id: value,
                definition,
            } => {
                if expand
                    && self.expanded(id)
                    && let DefSite::InstResult { block, inst } = *definition
                {
                    let node = self
                        .provenance
                        .statement(Site::Inst(block, inst))
                        .expect("verified definition");
                    let NodeKind::Statement { operands, .. } = &self.nodes[node.0].kind else {
                        unreachable!()
                    };
                    write!(out, "{:?}(", self.operation(node).expect("operation"))?;
                    self.write_args(out, operands, false)?;
                    out.push(')');
                } else if let Some(name) = self.expression_name(id) {
                    out.push_str(name);
                } else {
                    write!(out, "%{}", value.0)?;
                }
                if let Some(hint) = self.display_hint(id) {
                    write!(out, " /* {}: {} */", hint.kind(), note_text(hint.text()))?;
                }
            }
        }
        Ok(())
    }
    fn write_args(&self, out: &mut String, args: &[ExprId], expand: bool) -> fmt::Result {
        for (i, &id) in args.iter().enumerate() {
            if i != 0 {
                out.push_str(", ");
            }
            self.write_expr(out, id, expand)?;
        }
        Ok(())
    }
    fn write_edge(&self, out: &mut String, edge: &DecompEdge) -> fmt::Result {
        write!(out, "bb{}(", edge.target.0)?;
        for (i, binding) in edge.bindings.iter().enumerate() {
            if i != 0 {
                out.push_str(", ");
            }
            let target = self.block(edge.target).expect("verified target");
            let NodeKind::Block { parameters, .. } = &self.nodes[target.0].kind else {
                unreachable!()
            };
            self.write_expr(out, parameters[i], false)?;
            out.push_str(" := ");
            self.write_expr(out, binding.argument, true)?;
        }
        out.push(')');
        Ok(())
    }
}

impl Zoom<'_> {
    pub fn render(&self) -> String {
        let mut out = String::new();
        if let Some(comment) = self.function.comment() {
            writeln!(out, "// {}", note_text(comment)).expect("String write");
        }
        write!(out, "fn {}", self.function.name()).expect("String write");
        self.write_body(&mut out).expect("String write");
        out
    }

    pub(super) fn write_body(&self, out: &mut String) -> fmt::Result {
        let f = self.function;
        out.push('(');
        if let NodeKind::Function { parameters, .. } = &f.nodes[f.root.0].kind {
            f.write_args(out, parameters, false)?;
        }
        writeln!(
            out,
            ") {{ // explicit projection; proof={}",
            f.status.label()
        )?;
        if let Some(facts) = f.facts.as_deref() {
            if let Some(scope) = &facts.authority.scope {
                writeln!(out, "  // proof scope: {}", note_text(scope))?;
            }
            if !facts.authority.premises.is_empty() {
                writeln!(
                    out,
                    "  // proof premises: {}",
                    note_text(&facts.authority.premises.join(", "))
                )?;
            }
            for branch in &facts.branches {
                writeln!(out, "  // {}", note_text(branch))?;
            }
        }
        if let super::ProofStatus::Incomplete { reason } = f.proof_status() {
            writeln!(out, "  // proof incomplete: {}", note_text(reason))?;
        }
        for (&id, comment) in &f.presentation.comments {
            if let NodeKind::Loop { header, .. } = f.nodes[id.0].kind {
                writeln!(out, "  // loop bb{}: {}", header.0, note_text(comment))?;
            } else if let NodeKind::Labels { entries } = &f.nodes[id.0].kind {
                writeln!(out, "  // labels {entries:?}: {}", note_text(comment))?;
            }
        }
        if let Some(summary) = &self.omitted {
            writeln!(
                out,
                "  // omitted {} blocks, {} sites; entry_omitted={}",
                summary.blocks, summary.sites, self.entry_omitted
            )?;
            for cut in &summary.boundary {
                write!(out, "  // boundary bb{}[{}] -> ", cut.from.0, cut.ordinal)?;
                f.write_edge(out, cut.edge)?;
                out.push('\n');
            }
            for &id in &self.external_defs {
                out.push_str("  // external ");
                f.write_expr(out, id, false)?;
                out.push('\n');
            }
        }
        for &id in &self.blocks {
            let node = &f.nodes[id.0];
            let NodeKind::Block { block, parameters } = &node.kind else {
                unreachable!()
            };
            if let Some(comment) = f.node_comment(id) {
                writeln!(out, "  // {}", note_text(comment))?;
            }
            write!(out, "  bb{}(", block.0)?;
            f.write_args(out, parameters, false)?;
            out.push_str("):\n");
            for &item in &node.children {
                if let Some(comment) = f.node_comment(item) {
                    writeln!(out, "    // {}", note_text(comment))?;
                }
                out.push_str("    ");
                match &f.nodes[item.0].kind {
                    NodeKind::Statement {
                        results, operands, ..
                    } => {
                        if !results.is_empty() {
                            f.write_args(out, results, false)?;
                            out.push_str(" = ");
                        }
                        write!(out, "{:?}(", f.operation(item).expect("verified statement"))?;
                        f.write_args(out, operands, true)?;
                        out.push(')');
                    }
                    NodeKind::Transfer {
                        kind,
                        operands,
                        edges,
                        ..
                    } if edges.len() == 2 => {
                        let inverted =
                            f.inverted(item) ^ matches!(kind, TransferKind::If { inverted: true });
                        out.push_str(if inverted { "if (!(" } else { "if ((" });
                        f.write_expr(out, operands[0], true)?;
                        out.push_str(")) goto ");
                        f.write_edge(out, &edges[usize::from(inverted)])?;
                        out.push_str("; else goto ");
                        f.write_edge(out, &edges[usize::from(!inverted)])?;
                    }
                    NodeKind::Transfer {
                        kind,
                        operands,
                        edges,
                        ..
                    } => {
                        if *kind != TransferKind::Jump {
                            write!(out, "{kind:?}(")?;
                            f.write_args(out, operands, true)?;
                            out.push(')');
                        }
                        for edge in edges {
                            out.push_str(" goto ");
                            f.write_edge(out, edge)?;
                        }
                    }
                    NodeKind::Function { .. }
                    | NodeKind::Loop { .. }
                    | NodeKind::Labels { .. }
                    | NodeKind::Block { .. } => unreachable!("verified statement"),
                }
                out.push_str(";\n");
            }
        }
        writeln!(out, "}}")
    }
}
