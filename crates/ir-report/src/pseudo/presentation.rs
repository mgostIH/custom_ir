//! Reversible ID-keyed presentation edits. The verified display schedule and
//! its semantic owners never change during presentation.
use super::{
    DecompFunc, EditError, ExprId, ExprKind, NodeId, NodeKind, TransferKind,
    render::simple_identifier,
};
use ir_core::{
    ast::{BlockId, ValueId, Width},
    provenance::Site,
    verified::DefSite,
};
use std::collections::{BTreeMap, BTreeSet};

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
}

impl<S, W> super::ast::Arena<S, W> {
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
}

impl DecompFunc {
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
        // FP expansion changes literal/flag spelling at the producer only.
        if !matches!(instruction.op, ir_core::ast::Op::Fp(_))
            && (!instruction.op.is_total_pure() || instruction.results.len() != 1)
        {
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
}
