//! Transitivity through one total deterministic reference, not through two
//! existential summaries. Only the original-IR checker can issue a refinement.

use super::{
    CheckedSummary, Consume, Error, ObservationPolicy, Procedure, RawExprArena, Solver,
    StreamDomain, StreamMonitor, StreamPoint, StreamSpec, SubjectKey, TerminationRequirement,
    TerminationStatus, lemma::clean,
};
use std::{collections::BTreeSet, fmt};

/// Proof of the local consume rule on every path reaching this phase. Keep
/// the issuing induction attached: this is not evidence of reachability.
#[derive(Debug)]
pub struct ConsumeProof<'a> {
    refinement: &'a CheckedRefinement,
    point: &'a StreamPoint,
    action: &'a Consume,
}

impl<'a> ConsumeProof<'a> {
    pub fn refinement(&self) -> &'a CheckedRefinement {
        self.refinement
    }
    pub fn point(&self) -> &'a StreamPoint {
        self.point
    }
    pub fn action(&self) -> &'a Consume {
        self.action
    }
}

/// The private monitor installation, not the shape or labels of a summary's
/// postconditions, establishes the deterministic history of the ghost state.
/// ```compile_fail
/// use ir_sat::proof::{CheckedRefinement, CheckedSummary};
/// fn forge(summary: CheckedSummary) -> CheckedRefinement { summary.into() }
/// ```
#[derive(Debug)]
pub struct CheckedRefinement {
    subject: SubjectKey,
    summary: CheckedSummary,
    monitor: StreamMonitor,
}

impl StreamMonitor {
    pub fn check(
        self,
        raw: &RawExprArena,
        s: &mut Solver,
        mut plan: Procedure<'_>,
        edge_budget: usize,
    ) -> Result<CheckedRefinement, Error> {
        clean(s)?;
        let requested = self.install(raw, s, &mut plan)?;
        let summary = plan.check_requested(s, requested, edge_budget)?;
        Ok(CheckedRefinement {
            subject: SubjectKey::new(summary.program()),
            summary,
            monitor: self,
        })
    }
}

impl CheckedRefinement {
    pub fn subject(&self) -> &SubjectKey {
        &self.subject
    }
    pub fn summary(&self) -> &CheckedSummary {
        &self.summary
    }
    pub fn monitor(&self) -> &StreamMonitor {
        &self.monitor
    }
    pub fn consumes(&self) -> impl Iterator<Item = ConsumeProof<'_>> {
        self.monitor.points.iter().filter_map(|point| {
            point.consume.as_ref().map(|action| ConsumeProof {
                refinement: self,
                point,
                action,
            })
        })
    }
}

/// A request, never evidence. Under `Partial`, agreement is conditional on
/// both machines returning; it makes no claim that either machine returns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EquivalenceProblem {
    pub left: SubjectKey,
    pub right: SubjectKey,
    pub reference: StreamSpec,
    pub domain: StreamDomain,
    pub observation: ObservationPolicy,
    pub assumptions: BTreeSet<String>,
    pub termination: TerminationRequirement,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompositionError {
    Subject,
    Reference,
    InputMapping,
    Domain,
    Observation,
    Environment,
    Termination,
}

impl fmt::Display for CompositionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "incompatible stream refinement: {self:?}")
    }
}
impl std::error::Error for CompositionError {}

#[derive(Debug)]
pub struct CheckedEquivalence<'a> {
    left: &'a CheckedRefinement,
    right: &'a CheckedRefinement,
    request: &'a EquivalenceProblem,
}

impl<'a> CheckedEquivalence<'a> {
    pub fn request(&self) -> &'a EquivalenceProblem {
        self.request
    }
    pub fn refinements(&self) -> (&'a CheckedRefinement, &'a CheckedRefinement) {
        (self.left, self.right)
    }
}

/// The complete output policy and preservation of every residual effect
/// were proved at each exit. No caller-provided `effects_match` flag exists.
/// Composition compares raw identities only, never terms from two solvers.
pub fn compose_refinements<'a>(
    left: &'a CheckedRefinement,
    right: &'a CheckedRefinement,
    request: &'a EquivalenceProblem,
) -> Result<CheckedEquivalence<'a>, CompositionError> {
    if left.subject != request.left || right.subject != request.right {
        return Err(CompositionError::Subject);
    }
    if left.summary.target() != right.summary.target() {
        return Err(CompositionError::Environment);
    }
    for side in [left, right] {
        let monitor = &side.monitor;
        if monitor.reference != request.reference {
            return Err(CompositionError::Reference);
        }
        if monitor.domain.bindings != request.domain.bindings {
            return Err(CompositionError::InputMapping);
        }
        if monitor.domain.requested != request.domain.requested {
            return Err(CompositionError::Domain);
        }
        if monitor.observation != request.observation {
            return Err(CompositionError::Observation);
        }
        if side.summary.assumptions() != &request.assumptions {
            return Err(CompositionError::Environment);
        }
        if request.termination == TerminationRequirement::Total
            && side.summary.termination() != TerminationStatus::Total
        {
            return Err(CompositionError::Termination);
        }
    }
    Ok(CheckedEquivalence {
        left,
        right,
        request,
    })
}
