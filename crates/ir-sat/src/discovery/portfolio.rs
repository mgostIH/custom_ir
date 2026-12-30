//! Untrusted family interface (§4d.2, §5.13). Sampling produces observations,
//! candidates and a plan for independent checking. None is a proof capability.
use std::collections::BTreeMap;

use crate::compare::{DisjointIoDomain, Side};
use ir_analysis::transition::{EffectSummary, MemoryEffect, TransitionCandidate, collect_effects};
use ir_core::{
    ast::{Binary, BlockId, Function, Inst, Op, Operand, RegId, Term, Width},
    provenance::Site,
    verified::{DefSite, VerifiedFunction},
};

use super::{
    continuation::{implicit_clobber, reaching_blocks},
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

/// Memory-bearing regions need a checked, candidate-specific effect inventory.
/// This is a discovery filter; safety along *all* paths remains a proof goal.
pub struct EffectRegion<'a, G> {
    region: G,
    transition: &'a TransitionCandidate,
}

trait ProbeRegion {
    fn contains(&self, x: u128) -> bool;
    fn admits(&self, t: &TransitionCandidate) -> bool;
    fn models_draws(&self, _t: &TransitionCandidate) -> bool {
        false
    }
}

impl<G: Fn(u128) -> bool> ProbeRegion for G {
    fn contains(&self, x: u128) -> bool {
        self(x)
    }
    fn admits(&self, t: &TransitionCandidate) -> bool {
        t.effects.memory.is_empty()
    }
}

impl<G: Fn(u128) -> bool> ProbeRegion for EffectRegion<'_, G> {
    fn contains(&self, x: u128) -> bool {
        (self.region)(x)
    }
    fn admits(&self, t: &TransitionCandidate) -> bool {
        std::ptr::eq(self.transition, t)
    }
    fn models_draws(&self, t: &TransitionCandidate) -> bool {
        self.admits(t) && !t.effects.input_reads.is_empty()
    }
}

fn definition<'a>(f: &VerifiedFunction<'a>, op: &Operand) -> Option<&'a Inst> {
    let Operand::Value(id) = op else { return None };
    let DefSite::InstResult { block, inst } = f.value_def(*id)?.site else {
        return None;
    };
    Some(&f.function().blocks[block.0 as usize].insts[inst])
}

fn operand_width(f: &VerifiedFunction<'_>, op: &Operand) -> Option<Width> {
    match op {
        Operand::Imm(bits) => Some(bits.width()),
        Operand::Value(id) => f.value_def(*id).map(|def| def.width),
    }
}

fn literal(f: &VerifiedFunction<'_>, op: &Operand) -> Option<u64> {
    if operand_width(f, op) != Some(Width::B64) {
        return None;
    }
    match op {
        Operand::Imm(bits) => Some(bits.low_u64()),
        Operand::Value(_) => {
            let Op::Const(bits) = &definition(f, op)?.op else {
                return None;
            };
            Some(bits.low_u64())
        }
    }
}

/// Conservative upper bound for common table and output indices. Never infer
/// a bound merely from an address role, alias hint, or observed sample.
fn index_bound(f: &VerifiedFunction<'_>, op: &Operand) -> Option<u64> {
    if let Some(value) = literal(f, op) {
        return Some(value);
    }
    let inst = definition(f, op)?;
    match (&inst.op, inst.args.as_slice()) {
        (Op::ZExt(Width::B64), [Operand::Value(id)]) => {
            let width = f.value_def(*id)?.width.bits();
            1u64.checked_shl(width.into()).map(|n| n - 1)
        }
        (Op::Binary(Binary::And), [x, y]) => literal(f, x).or_else(|| literal(f, y)),
        _ => None,
    }
}

struct AccessPolicy<'a> {
    f: VerifiedFunction<'a>,
    domain: DisjointIoDomain,
    image: &'a Side<'a>,
}

impl AccessPolicy<'_> {
    fn register(&self, op: &Operand) -> Option<RegId> {
        let Op::ReadReg(id, Width::B64) = definition(&self.f, op)?.op else {
            return None;
        };
        Some(id)
    }

    fn stable_pointers(&self, region: &[BlockId]) -> bool {
        let d = self.domain;
        let pointers = [d.input_pointer(), d.output_pointer(), d.stack_pointer()];
        reaching_blocks(self.f.block_count(), region.iter().copied(), |b| {
            self.f.predecessors(b).expect("verified block")
        })
        .all(|id| {
            let block = &self.f.function().blocks[id.0 as usize];
            !matches!(block.term, Term::Call { .. })
                && !block.insts.iter().any(|inst| {
                    implicit_clobber(&inst.op)
                        || matches!(inst.op, Op::WriteReg(reg, _) if pointers.contains(&reg))
                })
        })
    }

    /// The analysis intentionally marks all host draws opaque. Only the
    /// original x86 undefined-flag source is modeled by this I/O profile.
    fn modeled_effects(&self, actual: &EffectSummary, claimed: &EffectSummary) -> bool {
        actual.calls.is_empty()
            && actual.indirect_jumps.is_empty()
            && actual.observations.is_empty()
            && actual.device_ops.is_empty()
            && actual.barriers.is_empty()
            && actual.havocs.is_empty()
            && actual.traps.is_empty()
            && actual.fp_ops.is_empty()
            && (!actual.has_opaque_effect || !actual.input_reads.is_empty())
            && actual
                .input_reads
                .iter()
                .map(|o| o.original)
                .eq(claimed.input_reads.iter().map(|o| o.original))
            && actual.input_reads.iter().all(|draw| {
                let Site::Inst(block, i) = draw.original else {
                    return false;
                };
                matches!(
                    self.f.function().blocks[block.0 as usize].insts[i].op,
                    Op::ReadInput(0, Width::B16)
                )
            })
    }

    fn accepts(&self, effect: &MemoryEffect) -> bool {
        let Some(address) = &effect.address else {
            return false;
        };
        let bytes = u64::from(effect.access.width.bits() / 8);
        let write = effect.is_write;
        let d = self.domain;
        let object = |base: &Operand, max_offset: u64| {
            let Some(end) = max_offset.checked_add(bytes) else {
                return false;
            };
            if let Some(reg) = self.register(base) {
                if reg == d.input_pointer() {
                    return !write && end <= d.min_len();
                }
                return reg == d.output_pointer()
                    && end <= DisjointIoDomain::OUTPUT_CAPACITY.into();
            }
            !write
                && literal(&self.f, base).is_some_and(|start| {
                    self.image
                        .ranges()
                        .any(|(lo, hi)| start >= lo && start <= hi && end - 1 <= hi - start)
                })
        };
        if operand_width(&self.f, address) != Some(Width::B64) {
            return false;
        }
        if object(address, 0) {
            return true;
        }
        let Some(inst) = definition(&self.f, address) else {
            return false;
        };
        let [a, b] = inst.args.as_slice() else {
            return false;
        };
        if self.register(a) == Some(d.stack_pointer())
            && let Some(n) = literal(&self.f, b)
        {
            let depth = if matches!(inst.op, Op::Binary(Binary::Sub)) {
                n
            } else if matches!(inst.op, Op::Binary(Binary::Add)) {
                n.wrapping_neg()
            } else {
                return false;
            };
            return depth >= bytes && depth <= d.stack_bytes();
        }
        matches!(inst.op, Op::Binary(Binary::Add))
            && [(a, b), (b, a)].into_iter().any(|(base, index)| {
                index_bound(&self.f, index).is_some_and(|bound| object(base, bound))
            })
    }
}

impl<F: Fn(u128) -> u128, G: Fn(u128) -> bool> AffineFamily<F, G> {
    /// Recover permitted regions from the original SSA definitions. Bind the
    /// result to this immutable candidate, not just its header or effect count.
    pub fn with_io_effects<'a>(
        self,
        transition: &'a TransitionCandidate,
        function: &Function,
        domain: DisjointIoDomain,
        image: &Side<'_>,
    ) -> Result<AffineFamily<F, EffectRegion<'a, G>>, Compatibility> {
        let f = VerifiedFunction::verify(function).map_err(|_| Compatibility::IncompleteCut)?;
        image
            .validate_io()
            .map_err(|_| Compatibility::NonScalarEffects)?;
        if transition
            .region
            .body
            .iter()
            .any(|b| b.0 as usize >= function.blocks.len())
        {
            return Err(Compatibility::IncompleteCut);
        }
        let actual = collect_effects(function, &transition.region, None, None);
        let policy = AccessPolicy { f, domain, image };
        if !policy.modeled_effects(&actual, &transition.effects) {
            return Err(Compatibility::OpaqueEffects);
        }
        let memory = &transition.effects.memory;
        if !policy.stable_pointers(&transition.region.body)
            || actual.memory.len() != memory.len()
            || actual.memory.iter().zip(memory).any(|(a, b)| {
                a.origin.original != b.origin.original
                    || a.is_write != b.is_write
                    || a.address != b.address
                    || a.access != b.access
                    || !policy.accepts(a)
            })
        {
            return Err(Compatibility::NonScalarEffects);
        }
        let bound = AffineFamily {
            key: self.key,
            width: self.width,
            algebra: self.algebra,
            evaluate: self.evaluate,
            region: EffectRegion {
                region: self.region,
                transition,
            },
        };
        let compatibility = bound.compatible(transition);
        if compatibility == Compatibility::Compatible {
            Ok(bound)
        } else {
            Err(compatibility)
        }
    }
}

impl<F: Fn(u128) -> u128, G: ProbeRegion> HypothesisFamily for AffineFamily<F, G> {
    fn compatible(&self, transition: &TransitionCandidate) -> Compatibility {
        let effects = &transition.effects;
        if !transition.cuts.complete || transition.irreducible || transition.region.irreducible {
            Compatibility::IncompleteCut
        } else if transition.has_unresolved_call
            || ((transition.has_opaque_effect
                || effects.has_opaque_effect
                || !effects.input_reads.is_empty())
                && !self.region.models_draws(transition))
            || !effects.calls.is_empty()
            || !effects.indirect_jumps.is_empty()
        {
            Compatibility::OpaqueEffects
        } else if !effects.fp_ops.is_empty()
            || !self.region.admits(transition)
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
        let Some(fit) = AffineFit::fit(
            self.algebra,
            self.width,
            |x| self.region.contains(x),
            &self.evaluate,
        ) else {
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
            if !probe.points().into_iter().all(|x| self.region.contains(x)) {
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
