//! Checked, presentation-only changes. No deserialized data or user-written
//! proof note can suppress a node, eliminate an effect, or rewrite an edge.
use std::{
    collections::BTreeSet,
    fmt,
    io::{self, Write},
};

use ir_core::{
    ast::BlockId,
    provenance::{Address, Site},
    verified::DefSite,
};

use super::{
    BoundaryEdge, DecompFunc, DecompSubject, NodeKind, OmittedRegion, ProofAuthority,
    ProofCompleteness, ProofSource, ProofValidity, Zoom,
    render::{note_text, simple_identifier},
};

/// Even an in-process SAT summary is only descriptive here. A semantic edit
/// needs a newly admitted analysis, not a different presentation revision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofAnnotation {
    pub subject: DecompSubject,
    pub authority: ProofAuthority,
    pub note: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EditError {
    InvalidName,
    ProofSubjectMismatch,
    UnknownBlock(BlockId),
    EmptySelection,
    UnknownNode,
    InvalidExpression,
    NotARegion,
    NotAConditional,
    InvalidHint,
    InvalidWitness,
}

impl fmt::Display for EditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidName => f.write_str("expected a simple or qualified function identifier"),
            Self::ProofSubjectMismatch => {
                f.write_str("proof belongs to a different semantic subject")
            }
            Self::UnknownBlock(block) => write!(f, "unknown block bb{}", block.0),
            Self::EmptySelection => f.write_str("zoom requires at least one block"),
            Self::UnknownNode => f.write_str("unknown AST node"),
            Self::InvalidExpression => f.write_str("expected an eligible SSA expression"),
            Self::NotARegion => f.write_str("expected a block or loop/labels region"),
            Self::NotAConditional => {
                f.write_str("expected a two-arm branch, not a guard or switch")
            }
            Self::InvalidHint => f.write_str("expected a nonempty printable display hint"),
            Self::InvalidWitness => {
                f.write_str("counterexample does not replay on the selected body")
            }
        }
    }
}
impl std::error::Error for EditError {}

impl DecompFunc {
    /// Rename only the display header. As for comments, editing a strict
    /// listing explicitly leaves the byte-compatible projection (`strict()`).
    pub fn rename(&mut self, new_name: impl Into<String>) -> Result<(), EditError> {
        let new_name = new_name.into();
        if !new_name.split("::").all(simple_identifier) {
            return Err(EditError::InvalidName);
        }
        let NodeKind::Function { name, .. } = &mut self.nodes[self.root.0].kind else {
            unreachable!()
        };
        if *name != new_name {
            *name = new_name;
            self.presentation.name_edited = true;
            self.revision += 1;
        }
        Ok(())
    }

    /// Set or clear the root comment. Control characters are escaped on display.
    pub fn set_comment(&mut self, text: Option<String>) {
        let NodeKind::Function { comment, .. } = &mut self.nodes[self.root.0].kind else {
            unreachable!()
        };
        if *comment != text {
            *comment = text;
            self.presentation.comment_edited = true;
            self.revision += 1;
        }
    }

    pub fn annotate_proof(&mut self, annotation: ProofAnnotation) -> Result<(), EditError> {
        if annotation.subject != self.subject {
            return Err(EditError::ProofSubjectMismatch);
        }
        if self.proof.as_ref() != Some(&annotation) {
            self.proof = Some(annotation);
            self.revision += 1;
        }
        Ok(())
    }
}

impl<S, W> super::ast::Arena<S, W> {
    pub(super) fn write_annotations(&self, out: &mut impl Write) -> io::Result<()> {
        if let Some(comment) = self.comment() {
            writeln!(out, "// {}", note_text(comment))?;
        }
        if let Some(annotation) = &self.proof {
            let authority = &annotation.authority;
            let source = match authority.source {
                ProofSource::SatSmt => "sat-smt",
                ProofSource::External => "external",
                ProofSource::Unknown => "unknown",
            };
            writeln!(
                out,
                "// Proof note (descriptive): {} [source={source}{}{}]{}",
                note_text(&annotation.note),
                if authority.validity == ProofValidity::Unverified {
                    "; unverified"
                } else {
                    ""
                },
                if authority.completeness == ProofCompleteness::Unknown {
                    "; completeness=unknown"
                } else {
                    ""
                },
                note_text(&authority.suffix())
            )?;
        }
        Ok(())
    }
}

impl DecompFunc {
    /// Replay the checked display program with this presentation revision.
    pub fn render(&self) -> String {
        super::render::text(self, None)
    }

    /// Collapse and zoom intersect; neither changes the semantic selection.
    pub(super) fn collapsed_projection(&self, zoom: Option<&Zoom<'_>>) -> Option<Zoom<'_>> {
        if self.presentation.collapsed.is_empty() {
            return None;
        }
        let mut visible = self.visible_blocks();
        if let Some(z) = zoom {
            visible.retain(|b| z.blocks.binary_search(&self.blocks[b.0 as usize]).is_ok());
        }
        // An empty selection isn't a valid Zoom. If collapse would hide
        // the entire selection, retain the requested view and its cuts.
        (!visible.is_empty()).then(|| self.project(&visible, None))
    }

    /// Project a block set without editing the tree or re-running recovery.
    /// Incoming and outgoing boundary edges are both retained, in CFG order.
    pub fn zoom(
        &self,
        selection: impl IntoIterator<Item = BlockId>,
    ) -> Result<Zoom<'_>, EditError> {
        let selected: BTreeSet<_> = selection.into_iter().collect();
        let total = self.owner.function().blocks.len();
        let Some(&last) = selected.last() else {
            return Err(EditError::EmptySelection);
        };
        if last.0 as usize >= total {
            return Err(EditError::UnknownBlock(last));
        }
        Ok(self.project(&selected, None))
    }

    /// Reverse machine lookup uses the full context and includes folded uses.
    /// The entry address also names the entry block even when the lifter
    /// attached no bundle to pure setup instructions.
    pub fn zoom_at(&self, pc: Address, radius: usize) -> Result<Zoom<'_>, EditError> {
        let mut selected: BTreeSet<_> = self
            .provenance
            .for_pc(pc)
            .iter()
            .filter_map(|&id| {
                if let NodeKind::Block { block, .. } = self.nodes[id.0].kind {
                    Some(block)
                } else {
                    None
                }
            })
            .collect();
        if pc == self.subject.entry {
            selected.insert(BlockId(0));
        }
        if selected.is_empty() {
            return Err(EditError::EmptySelection);
        }
        let mut wave: Vec<_> = selected.iter().copied().collect();
        for _ in 0..radius {
            if wave.is_empty() {
                break;
            }
            let mut next = Vec::new();
            for block in wave {
                let i = block.0 as usize;
                for other in self.predecessors[i].iter().copied().chain(
                    self.owner.function().blocks[i]
                        .term
                        .edges()
                        .map(|e| e.block),
                ) {
                    if selected.insert(other) {
                        next.push(other);
                    }
                }
            }
            wave = next;
        }
        Ok(self.project(&selected, None))
    }
}

impl<S, W> super::ast::Arena<S, W> {
    pub(super) fn project(
        &self,
        selected: &BTreeSet<BlockId>,
        slice: Option<&BTreeSet<Site>>,
    ) -> super::ast::Projection<'_, S, W> {
        // A slice removes individual printed definitions even when every
        // block is selected. Folded producers still belong to their use.
        let skipped = |site| {
            slice.is_some_and(|owners| {
                !owners.contains(&site)
                    && super::render::visible(
                        self.display.site(site).expect("verified site").disposition,
                    )
            })
        };
        let mut blocks = Vec::with_capacity(selected.len());
        let mut omitted = OmittedRegion {
            blocks: self.blocks.len() - selected.len(),
            sites: self.provenance.sites.len(),
            boundary: Vec::new(),
        };
        let mut external = BTreeSet::new();
        let mut import = |id: super::ExprId| {
            if let super::ExprKind::Value { definition, .. } = self.expressions[id.0].kind {
                let outside = match definition {
                    DefSite::FunctionParam => !selected.contains(&BlockId(0)),
                    DefSite::BlockParam(b) => !selected.contains(&b),
                    DefSite::InstResult { block, inst } => {
                        !selected.contains(&block) || skipped(Site::Inst(block, inst))
                    }
                };
                if outside {
                    external.insert(id);
                }
            }
        };
        let mut require = |id| {
            import(id);
            // A selected, elided instruction may reuse a projection in
            // another block. Cut parameters retain their own edge bindings.
            if let super::ExprKind::Value { definition: DefSite::InstResult { block, .. }, .. } = self.expressions[id.0].kind
                && selected.contains(&block)
                && self.display.resolve(id) != id
            {
                import(self.display.resolve(id));
            }
        };
        let mut inspect_edges = |from: BlockId, incoming: Option<BlockId>| {
            let id = self.blocks[from.0 as usize];
            let term = self.nodes[id.0].children.last().expect("verified block");
            let NodeKind::Transfer { edges, .. } = &self.nodes[term.0].kind else {
                unreachable!()
            };
            for (ordinal, edge) in edges.iter().enumerate() {
                if incoming.map_or_else(|| !selected.contains(&edge.target), |to| edge.target == to)
                {
                    omitted.boundary.push(BoundaryEdge {
                        from,
                        ordinal,
                        edge,
                    });
                }
            }
        };
        for &block in selected {
            let i = block.0 as usize;
            let id = self.blocks[i];
            blocks.push(id);
            let children = &self.nodes[id.0].children;
            omitted.sites -= children.len();
            if omitted.blocks == 0 && slice.is_none() {
                continue;
            }
            for child in children {
                match &self.nodes[child.0].kind {
                    NodeKind::Statement {
                        block,
                        index,
                        operands,
                        ..
                    } => {
                        let site = Site::Inst(*block, *index);
                        if !skipped(site) {
                            operands.iter().copied().for_each(&mut require);
                            // A recovered operation can name a capture behind
                            // an imported intermediate, e.g. rm(mxcsr).
                            self.display.site(site).expect("verified statement")
                                .recovery.visit_expressions(&mut require);
                        }
                    }
                    NodeKind::Transfer {
                        block, operands, edges, ..
                    } => {
                        operands.iter().copied().for_each(&mut require);
                        // A recovered guard may consume the pointer behind
                        // the original condition, even across a projection cut.
                        self.display.site(Site::Term(*block)).expect("verified transfer")
                            .recovery.visit_expressions(&mut require);
                        edges
                            .iter()
                            .flat_map(|edge| &edge.bindings)
                            .for_each(|b| require(b.argument));
                    }
                    NodeKind::Function { .. }
                    | NodeKind::Loop { .. }
                    | NodeKind::Labels { .. }
                    | NodeKind::Block { .. } => unreachable!("verified block"),
                }
            }
            inspect_edges(block, None);
            let mut last = None;
            for &from in &self.predecessors[i] {
                if last != Some(from) && !selected.contains(&from) {
                    inspect_edges(from, Some(block));
                }
                last = Some(from);
            }
        }
        omitted
            .boundary
            .sort_unstable_by_key(|e| (e.from, e.ordinal));
        for cut in &omitted.boundary {
            for binding in &cut.edge.bindings {
                require(binding.argument);
            }
        }
        super::ast::Projection {
            function: self,
            blocks,
            entry_omitted: !selected.contains(&BlockId(0)),
            external_defs: external.into_iter().collect(),
            omitted: (omitted.blocks != 0).then_some(omitted),
        }
    }
}
