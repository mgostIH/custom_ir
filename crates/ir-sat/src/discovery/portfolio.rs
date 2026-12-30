//! Untrusted family interface (§4d.2, §5.13). Sampling produces observations,
//! candidates and a plan for independent checking. None is a proof capability.
use std::collections::BTreeMap;

use ir_analysis::transition::TransitionCandidate;
use ir_core::ast::BlockId;

use super::{
    evidence_bus::{Evidence, EvidenceView, ExperimentScope},
    fingerprints::{
        AffineFit, Algebra, DifferentialProbe, LawSample, WordWidth, structured_probes,
    },
    scheduler::{Epoch, FamilyId, FamilyProgress, Ledger, Stop},
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CandidateKey(pub u64);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExperimentOrigin {
    EntryReplay(u64),
    CutReplay(u64),
    SyntheticState,
    SymbolicModel(u64),
}

/// Lineage handles into the execution owner's immutable snapshot/trace store.
/// These are diagnostics, not the capability to claim an entry discrepancy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionTrace {
    pub origin: ExperimentOrigin,
    pub before: Option<u64>,
    pub after: Option<u64>,
    pub branches: u64,
    pub accesses: u64,
    pub choices: u64,
}

/// Stores all four inputs *and* observations, not just a residual or the last
/// failing word. Optional machine trace handles follow the same tuple ordering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LawFailure {
    scope: ExperimentScope,
    candidate: CandidateKey,
    sample: LawSample,
    pub traces: Option<Box<[ExecutionTrace; 4]>>,
}

impl LawFailure {
    pub fn new(scope: ExperimentScope, candidate: CandidateKey, sample: LawSample) -> Option<Self> {
        (sample.residual() != 0).then_some(Self {
            scope,
            candidate,
            sample,
            traces: None,
        })
    }

    pub fn sample(&self) -> LawSample {
        self.sample
    }
    pub fn candidate(&self) -> CandidateKey {
        self.candidate
    }
    pub fn scope(&self) -> ExperimentScope {
        self.scope
    }

    pub(super) fn retained_bytes(&self) -> usize {
        size_of::<Self>()
            + self
                .traces
                .as_ref()
                .map_or(0, |_| size_of::<[ExecutionTrace; 4]>())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Compatibility {
    Compatible,
    IncompleteCut,
    OpaqueEffects,
    NonScalarEffects,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProposalError {
    Incompatible(Compatibility),
    InsufficientBudget,
    OutsideRegion,
    WrongFamily,
    WrongProblem,
}

/// Independently supplied discovery target, not a certificate-checker judgment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExpectedProblem {
    pub scope: ExperimentScope,
    pub header: BlockId,
    pub width: WordWidth,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Proposal {
    pub key: CandidateKey,
    pub target: ExpectedProblem,
    pub fit: AffineFit,
    pub replay: Option<DifferentialProbe>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProposalBatch(pub Result<Vec<Proposal>, ProposalError>);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbeBatch {
    pub probes: Vec<DifferentialProbe>,
    pub truncated: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RequiredCheck {
    DomainCoverage,
    Definedness,
    CoordinateEquation,
    FrameAndEffects,
    Initialization,
    Preservation,
    Observation,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObligationPlan {
    pub problem: ExpectedProblem,
    pub candidate: CandidateKey,
    pub equation: AffineFit,
    pub required: &'static [RequiredCheck],
}

/// One unit pays for one concrete evaluation or one evidence record inspected.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbeBudget {
    pub remaining: usize,
}

impl ProbeBudget {
    pub fn reserve(&mut self, units: usize) -> bool {
        if let Some(remaining) = self.remaining.checked_sub(units) {
            self.remaining = remaining;
            true
        } else {
            false
        }
    }
}

pub trait HypothesisFamily {
    fn compatible(&self, transition: &TransitionCandidate) -> Compatibility;
    fn propose(
        &self,
        transition: &TransitionCandidate,
        evidence: &EvidenceView<'_>,
        budget: &mut ProbeBudget,
    ) -> ProposalBatch;
    fn falsifiers(&self, proposal: &Proposal, budget: &mut ProbeBudget) -> ProbeBatch;
    fn obligations(
        &self,
        proposal: &Proposal,
        problem: &ExpectedProblem,
    ) -> Result<ObligationPlan, ProposalError>;
}

/// A scalar family for one supplied transition evaluator. The evaluator is not
/// trusted by the checker, even if it happens to be exact on the sample set.
pub struct AffineFamily<F, G> {
    pub key: CandidateKey,
    pub width: WordWidth,
    pub algebra: Algebra,
    pub region: G,
    pub evaluate: F,
}

impl<F: Fn(u128) -> u128, G: Fn(u128) -> bool> HypothesisFamily for AffineFamily<F, G> {
    fn compatible(&self, transition: &TransitionCandidate) -> Compatibility {
        let effects = &transition.effects;
        if !transition.cuts.complete || transition.irreducible || transition.region.irreducible {
            Compatibility::IncompleteCut
        } else if transition.has_unresolved_call
            || transition.has_opaque_effect
            || effects.has_opaque_effect
            || !effects.calls.is_empty()
            || !effects.input_reads.is_empty()
            || !effects.indirect_jumps.is_empty()
        {
            Compatibility::OpaqueEffects
        } else if !effects.fp_ops.is_empty()
            || !effects.memory.is_empty()
            || !effects.device_ops.is_empty()
            || !effects.barriers.is_empty()
            || !effects.havocs.is_empty()
            || !effects.traps.is_empty()
            || !effects.observations.is_empty()
        {
            Compatibility::NonScalarEffects
        } else {
            Compatibility::Compatible
        }
    }

    fn propose(
        &self,
        transition: &TransitionCandidate,
        evidence: &EvidenceView<'_>,
        budget: &mut ProbeBudget,
    ) -> ProposalBatch {
        let compatibility = self.compatible(transition);
        if compatibility != Compatibility::Compatible {
            return ProposalBatch(Err(ProposalError::Incompatible(compatibility)));
        }
        let samples = match self.algebra {
            Algebra::Gf2 => usize::from(self.width.bits()) + 1,
            Algebra::Modular => 2,
        };
        if !budget.reserve(samples) {
            return ProposalBatch(Err(ProposalError::InsufficientBudget));
        }
        let target = ExpectedProblem {
            scope: evidence.scope(),
            header: transition.header,
            width: self.width,
        };
        let mut replay = None;
        for (_, record) in evidence.records().take(budget.remaining) {
            budget.reserve(1);
            if let Evidence::Failure(failure) = record {
                let probe = failure.sample().probe();
                if probe.width() == self.width {
                    let [base, x, y, _] = probe.points();
                    replay = Some(DifferentialProbe::translated(
                        self.algebra,
                        self.width,
                        base,
                        x,
                        y,
                    ));
                    break;
                }
            }
        }
        let Some(fit) = AffineFit::fit(self.algebra, self.width, &self.region, &self.evaluate)
        else {
            return ProposalBatch(Err(ProposalError::OutsideRegion));
        };
        ProposalBatch(Ok(vec![Proposal {
            key: self.key,
            target,
            fit,
            replay,
        }]))
    }

    fn falsifiers(&self, proposal: &Proposal, budget: &mut ProbeBudget) -> ProbeBatch {
        let mut probes = Vec::new();
        if proposal.key != self.key
            || proposal.fit.algebra() != self.algebra
            || proposal.fit.width() != self.width
            || proposal
                .replay
                .is_some_and(|probe| probe.algebra() != self.algebra || probe.width() != self.width)
        {
            return ProbeBatch {
                probes,
                truncated: true,
            };
        }
        for probe in proposal
            .replay
            .into_iter()
            .chain(structured_probes(self.algebra, self.width))
        {
            if !probe.points().into_iter().all(&self.region) {
                continue;
            }
            if !budget.reserve(4) {
                return ProbeBatch {
                    probes,
                    truncated: true,
                };
            }
            probes.push(probe);
        }
        ProbeBatch {
            probes,
            truncated: false,
        }
    }

    fn obligations(
        &self,
        proposal: &Proposal,
        problem: &ExpectedProblem,
    ) -> Result<ObligationPlan, ProposalError> {
        if proposal.target != *problem || problem.width != self.width {
            return Err(ProposalError::WrongProblem);
        }
        if proposal.key != self.key
            || proposal.fit.algebra() != self.algebra
            || proposal.fit.width() != self.width
        {
            return Err(ProposalError::WrongFamily);
        }
        use RequiredCheck::*;
        Ok(ObligationPlan {
            problem: *problem,
            candidate: proposal.key,
            equation: proposal.fit.clone(),
            required: &[
                DomainCoverage,
                Definedness,
                CoordinateEquation,
                FrameAndEffects,
                Initialization,
                Preservation,
                Observation,
            ],
        })
    }
}

/// Search telemetry only. Even `Stop::Drained` means no work remains, not
/// that a candidate or any statement about the original program was proved.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiscoveryReport {
    pub stop: Stop,
    pub epochs: Vec<Epoch>,
    pub ledger: Ledger,
    pub progress: BTreeMap<FamilyId, FamilyProgress>,
}
