//! A proposed transfer contains the actual ordered instructions, not a
//! callback or an unconstrained post-state. Effects and faults are part of
//! those instructions. Ghost updates are not a machine instruction kind.

use super::{CheckedSummary, Error, SubjectKey};
use crate::receipt::Program;
use ir_core::ast::{Block, BlockId, Operand, Term};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OriginalEdge<'a> {
    pub source: BlockId,
    pub ordinal: usize,
    pub target: Option<BlockId>,
    pub guard: Option<(&'a Operand, bool)>,
    /// Block parameters, ordered state changes/accesses and the complete
    /// terminator (including call target and continuation bindings).
    pub block: &'a Block,
}

#[derive(Debug)]
pub struct TransitionDescription<'a> {
    pub subject: SubjectKey,
    pub edges: Vec<OriginalEdge<'a>>,
}

fn original_edges(program: &Program) -> impl Iterator<Item = OriginalEdge<'_>> {
    let body = program.original();
    body.reverse_postorder().iter().flat_map(|&source| {
        let block = &body.function().blocks[source.0 as usize];
        let mut successors = block.term.edges();
        (0..block.term.edges().count().max(1)).map(move |ordinal| OriginalEdge {
            source,
            ordinal,
            block,
            target: successors.next().map(|edge| edge.block),
            guard: if let Term::BranchIf { cond, .. } = &block.term {
                Some((cond, ordinal == 0))
            } else {
                None
            },
        })
    })
}

impl<'a> TransitionDescription<'a> {
    pub fn original(program: &'a Program) -> Self {
        Self {
            subject: SubjectKey::new(program),
            edges: original_edges(program).collect(),
        }
    }
}

/// Correspondence with a *checked original procedure*. Generic Execution
/// adapters and serialized edge descriptions cannot issue this capability.
/// ```compile_fail
/// use ir_sat::proof::{TransitionDescription, TransitionEvidence};
/// fn forge<'a>(p: TransitionDescription<'a>) -> TransitionEvidence<'a> { p.into() }
/// ```
#[derive(Debug)]
pub struct TransitionEvidence<'a> {
    transition: &'a TransitionDescription<'a>,
    derivation: &'a CheckedSummary,
}

impl<'a> TransitionEvidence<'a> {
    pub fn check(
        summary: &'a CheckedSummary,
        proposal: &'a TransitionDescription<'a>,
    ) -> Result<Self, Error> {
        let original = summary.program();
        if proposal.subject != SubjectKey::new(original)
            || !original_edges(original).eq(proposal.edges.iter().cloned())
        {
            return Err(Error::InvalidTransition);
        }
        Ok(Self {
            transition: proposal,
            derivation: summary,
        })
    }

    pub fn transition(&self) -> &TransitionDescription<'a> {
        self.transition
    }
    pub fn derivation(&self) -> &CheckedSummary {
        self.derivation
    }
}
