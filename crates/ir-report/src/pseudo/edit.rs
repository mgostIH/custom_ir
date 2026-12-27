//! Checked, presentation-only changes. No deserialized data or user-written
//! proof note can suppress a node, eliminate an effect, or rewrite an edge.
use std::{
    collections::BTreeSet,
    fmt::{self, Write},
};

use ir_core::ast::BlockId;

use super::{
    BoundaryEdge, DecompFunc, DecompSubject, NodeId, NodeKind, OmittedRegion, ProofAuthority,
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
        }
    }
}
impl std::error::Error for EditError {}

impl DecompFunc {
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

    /// Render directly from this AST, reusing the planned, immutable spelling
    /// of the body. Names and comments are never substituted into IR text.
    pub fn render(&self) -> String {
        let mut text = String::with_capacity(
            self.preamble.len() + 3 + self.name().len() + self.after_name.len(),
        );
        text.push_str(&self.preamble);
        if let Some(comment) = self.comment() {
            writeln!(text, "// {}", note_text(comment)).expect("String write");
        }
        if let Some(annotation) = &self.proof {
            let authority = &annotation.authority;
            let source = match authority.source {
                ProofSource::SatSmt => "sat-smt",
                ProofSource::External => "external",
                ProofSource::Unknown => "unknown",
            };
            writeln!(
                text,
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
            )
            .expect("String write");
        }
        text.push_str("fn ");
        text.push_str(self.name());
        text.push_str(&self.after_name);
        text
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
        let mut blocks = Vec::with_capacity(selected.len());
        let mut omitted = OmittedRegion {
            blocks: total - selected.len(),
            sites: 0,
            boundary: Vec::new(),
        };
        for (index, node) in self.nodes.iter().enumerate() {
            let NodeKind::Block { block, .. } = node.kind else {
                continue;
            };
            let visible = selected.contains(&block);
            if visible {
                blocks.push(NodeId(index));
            } else {
                omitted.sites += node.children.len();
            }
            if omitted.blocks != 0 {
                let term = node.children.last().expect("verified block terminator");
                let NodeKind::Transfer { edges, .. } = &self.nodes[term.0].kind else {
                    unreachable!()
                };
                for edge in edges {
                    if visible != selected.contains(&edge.target) {
                        omitted.boundary.push(BoundaryEdge { from: block, edge });
                    }
                }
            }
        }
        Ok(Zoom {
            function: self,
            blocks,
            omitted: (omitted.blocks != 0).then_some(omitted),
        })
    }
}
