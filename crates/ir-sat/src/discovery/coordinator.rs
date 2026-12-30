//! Frozen-DFA coordinator enforcing strict learner jurisdictions (§4a.12, §5.18).
//!
//! Rules enforced mechanically:
//! - A poisoned arbitrary cut state or supporting-invariant failure triggers
//!   invariant refinement (bumping `invariant_epoch`), NEVER DFA relearning.
//! - A genuine scalar-vs-DFA language disagreement backed by an entry replay
//!   is the ONLY normal route to revising the frozen DFA.
//! - A genuine paired scalar-vs-candidate implementation mismatch publishes a
//!   replayable discrepancy and never weakens or revises the frozen DFA.
//! - Sealing a simulation theorem requires zero open obligations, zero
//!   unclassified reachable states, and exact frozen-DFA identity parity.

use std::collections::BTreeSet;

use super::dfa::{FrozenDfa, StateId};
use super::ice::{DfaIdentity, IceConstraintId, PointId, PointOrigin};
use super::refinement::CandidateRelation;
use super::word::{WordArena, WordId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoordinatorComponent {
    ContinuationCompiler,
    SignatureClassifier,
    IceRefinement,
    DfaLearner,
    ReachabilityEngine,
    ProofKernel,
    Coordinator,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoordinatorBudget {
    pub max_iterations: u32,
    pub max_dfa_revisions: u32,
    pub max_suffix_epochs: u64,
    pub max_invariant_epochs: u64,
}

impl Default for CoordinatorBudget {
    fn default() -> Self {
        Self {
            max_iterations: 64,
            max_dfa_revisions: 8,
            max_suffix_epochs: 16,
            max_invariant_epochs: 32,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrozenReference {
    frozen: FrozenDfa,
    scalar_theorem_id: u64,
}

impl FrozenReference {
    pub fn new(frozen: FrozenDfa, scalar_theorem_id: u64) -> Self {
        Self {
            frozen,
            scalar_theorem_id,
        }
    }

    pub fn frozen(&self) -> &FrozenDfa {
        &self.frozen
    }

    pub fn identity(&self) -> DfaIdentity {
        let (spec_id, content_hash) = self.frozen.identity();
        DfaIdentity {
            spec_id,
            content_hash,
        }
    }

    pub fn scalar_theorem_id(&self) -> u64 {
        self.scalar_theorem_id
    }
}

/// Witness certifying that the caller's scalar evaluator actually executed on
/// the exact captured input bytes (copied out of the arena so distinct arenas
/// cannot alias the same `WordId`).
///
/// Full end-to-end `W5-U` proofs construct this from `ir-sat`'s `ReplayService`
/// over the reference's lifted original scalar body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedScalarReplay {
    trace_id: u64,
    word: WordId,
    word_bytes: Box<[u8]>,
    scalar_accepts: bool,
}

impl VerifiedScalarReplay {
    pub fn from_entry_replay(
        trace_id: u64,
        word: WordId,
        arena: &WordArena,
        evaluator: impl FnOnce(&[u8]) -> bool,
    ) -> Result<Self, SealError> {
        let bytes = arena.get(word).ok_or(SealError::UnknownWitnessWord)?;
        let scalar_accepts = evaluator(bytes);
        Ok(Self {
            trace_id,
            word,
            word_bytes: bytes.into(),
            scalar_accepts,
        })
    }

    pub fn trace_id(&self) -> u64 {
        self.trace_id
    }

    pub fn word(&self) -> WordId {
        self.word
    }

    pub fn word_bytes(&self) -> &[u8] {
        &self.word_bytes
    }

    pub fn scalar_accepts(&self) -> bool {
        self.scalar_accepts
    }
}

/// Witness certifying that a paired scalar-vs-candidate mismatch executed on
/// the exact captured bytes (preventing cross-arena `WordId` aliasing).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedPairedMismatch {
    trace_id: u64,
    word: WordId,
    word_bytes: Box<[u8]>,
    scalar_accepts: bool,
    candidate_accepts: bool,
}

impl VerifiedPairedMismatch {
    pub fn from_paired_replay(
        trace_id: u64,
        word: WordId,
        arena: &WordArena,
        scalar_eval: impl FnOnce(&[u8]) -> bool,
        candidate_eval: impl FnOnce(&[u8]) -> bool,
    ) -> Result<Self, SealError> {
        let bytes = arena.get(word).ok_or(SealError::UnknownWitnessWord)?;
        let scalar_accepts = scalar_eval(bytes);
        let candidate_accepts = candidate_eval(bytes);
        if scalar_accepts == candidate_accepts {
            return Err(SealError::WitnessUnresolved);
        }
        Ok(Self {
            trace_id,
            word,
            word_bytes: bytes.into(),
            scalar_accepts,
            candidate_accepts,
        })
    }

    pub fn trace_id(&self) -> u64 {
        self.trace_id
    }

    pub fn word(&self) -> WordId {
        self.word
    }

    pub fn word_bytes(&self) -> &[u8] {
        &self.word_bytes
    }

    pub fn scalar_accepts(&self) -> bool {
        self.scalar_accepts
    }

    pub fn candidate_accepts(&self) -> bool {
        self.candidate_accepts
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefinementRequest {
    ScalarLanguageMismatch {
        replay: VerifiedScalarReplay,
        dfa_accepts: bool,
        origin: PointOrigin,
    },
    MissingExperiment {
        states: (StateId, StateId),
    },
    CoordinateConflict {
        points: (PointId, PointId),
    },
    RelationConflict {
        constraint: IceConstraintId,
    },
    SupportingInvariantFailure {
        obligation_id: u64,
        cut_point: Option<PointId>,
        point_origin: Option<PointOrigin>,
    },
    ImplementationMismatch {
        mismatch: VerifiedPairedMismatch,
    },
    ResourceFailure {
        component: CoordinatorComponent,
        reason: &'static str,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoordinatorAction {
    RefineInvariant {
        reason: &'static str,
        obligation_id: Option<u64>,
        new_invariant_epoch: u64,
    },
    AddDistinguishingSuffix {
        states: (StateId, StateId),
        new_suffix_epoch: u64,
    },
    ExpandVocabularyOrPartition {
        reason: &'static str,
        points: Option<(PointId, PointId)>,
        constraint: Option<IceConstraintId>,
        new_invariant_epoch: u64,
    },
    ReviseFrozenDfa {
        word: WordId,
        replay_trace_id: u64,
        new_revision: u32,
    },
    PublishDiscrepancy {
        replay_trace_id: u64,
        input_word: WordId,
        word_bytes: Box<[u8]>,
    },
    StopWithBlocker {
        component: CoordinatorComponent,
        reason: &'static str,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObligationChecklist {
    pub relation_digest: u64,
    pub entry_closed: bool,
    pub transition_closed: bool,
    pub exit_closed: bool,
    pub progress_closed: bool,
    pub unclassified_reachable: usize,
}

/// Coordinator plan object (NOT a standalone checked program theorem — portable
/// assurance requires `custom-ir-theorem-cert-v2` verification).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SealedSimulationPlan {
    pub dfa: DfaIdentity,
    pub scalar_theorem_id: u64,
    pub invariant_epoch: u64,
    pub suffix_epoch: u64,
    pub dfa_revisions: u32,
    pub relation: CandidateRelation,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SealError {
    DfaIdentityMismatch,
    ChecklistMismatch,
    UnknownWitnessWord,
    WitnessUnresolved,
    UnauthorizedRevision,
    PendingDfaRevision,
    OpenDiscrepancy(u64),
    PersistentBlocker {
        component: CoordinatorComponent,
        reason: &'static str,
    },
    StaleEpoch,
    EpochBudgetExhausted,
    UnclassifiedMustBeBottom,
    OpenObligations(&'static str),
    UnclassifiedReachable(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrozenDfaCoordinator {
    reference: FrozenReference,
    retired_dfas: BTreeSet<DfaIdentity>,
    budget: CoordinatorBudget,
    iterations: u32,
    dfa_revisions: u32,
    invariant_epoch: u64,
    suffix_epoch: u64,
    pending_dfa_revision: Option<(WordId, Box<[u8]>, u64, bool)>,
    open_discrepancy: Option<(u64, WordId, Box<[u8]>)>,
    persistent_blocker: Option<(CoordinatorComponent, &'static str)>,
}

impl FrozenDfaCoordinator {
    pub fn new(reference: FrozenReference, budget: CoordinatorBudget) -> Self {
        Self {
            reference,
            retired_dfas: BTreeSet::new(),
            budget,
            iterations: 0,
            dfa_revisions: 0,
            invariant_epoch: 0,
            suffix_epoch: 0,
            pending_dfa_revision: None,
            open_discrepancy: None,
            persistent_blocker: None,
        }
    }

    pub fn has_pending_dfa_revision(&self) -> bool {
        self.pending_dfa_revision.is_some()
    }

    pub fn open_discrepancy(&self) -> Option<(u64, WordId, &[u8])> {
        self.open_discrepancy
            .as_ref()
            .map(|(trace_id, word, bytes)| (*trace_id, *word, bytes.as_ref()))
    }

    pub fn persistent_blocker(&self) -> Option<(CoordinatorComponent, &'static str)> {
        self.persistent_blocker
    }

    pub fn reference(&self) -> &FrozenReference {
        &self.reference
    }

    pub fn iterations(&self) -> u32 {
        self.iterations
    }

    pub fn dfa_revisions(&self) -> u32 {
        self.dfa_revisions
    }

    pub fn invariant_epoch(&self) -> u64 {
        self.invariant_epoch
    }

    pub fn suffix_epoch(&self) -> u64 {
        self.suffix_epoch
    }

    pub fn handle_request(
        &mut self,
        request: RefinementRequest,
        arena: &WordArena,
    ) -> CoordinatorAction {
        if self.iterations >= self.budget.max_iterations {
            let mut is_pending_retry = false;
            let valid_disagreement = match &request {
                RefinementRequest::ScalarLanguageMismatch {
                    replay,
                    dfa_accepts,
                    origin,
                } => {
                    if origin.is_entry_replay() {
                        let valid = self
                            .validate_scalar_mismatch(replay, *dfa_accepts, *origin, arena)
                            .is_ok();
                        if valid
                            && let Some((_, ref pending_bytes, _, pending_scalar)) =
                                self.pending_dfa_revision
                            && pending_bytes.as_ref() == replay.word_bytes()
                            && pending_scalar == replay.scalar_accepts()
                        {
                            is_pending_retry = true;
                        }
                        valid
                    } else {
                        self.validate_scalar_witness(replay, *dfa_accepts, arena)
                            .is_ok()
                    }
                }
                RefinementRequest::ImplementationMismatch { mismatch } => {
                    if self
                        .validate_implementation_mismatch(mismatch, arena)
                        .is_ok()
                    {
                        self.open_discrepancy = Some((
                            mismatch.trace_id(),
                            mismatch.word(),
                            mismatch.word_bytes().into(),
                        ));
                        true
                    } else {
                        false
                    }
                }
                RefinementRequest::MissingExperiment { .. }
                | RefinementRequest::CoordinateConflict { .. }
                | RefinementRequest::RelationConflict { .. }
                | RefinementRequest::SupportingInvariantFailure { .. }
                | RefinementRequest::ResourceFailure { .. } => true,
            };
            if is_pending_retry {
                return CoordinatorAction::StopWithBlocker {
                    component: CoordinatorComponent::Coordinator,
                    reason: "prior DFA revision has not been installed yet",
                };
            }
            if valid_disagreement && self.persistent_blocker.is_none() {
                self.persistent_blocker = Some((
                    CoordinatorComponent::Coordinator,
                    "outer iteration budget exhausted",
                ));
            }
            return CoordinatorAction::StopWithBlocker {
                component: CoordinatorComponent::Coordinator,
                reason: "outer iteration budget exhausted",
            };
        }
        self.iterations = self.iterations.saturating_add(1);

        match request {
            RefinementRequest::ScalarLanguageMismatch {
                replay,
                dfa_accepts,
                origin,
            } => {
                let word = replay.word();
                let replay_trace_id = replay.trace_id();
                let scalar_accepts = replay.scalar_accepts();
                if !origin.is_entry_replay() {
                    if let Err((component, reason)) =
                        self.validate_scalar_witness(&replay, dfa_accepts, arena)
                    {
                        return CoordinatorAction::StopWithBlocker { component, reason };
                    }
                    return self.bump_invariant(
                        "non-entry replay cannot revise frozen DFA; refine invariant instead",
                        None,
                    );
                }
                if let Err((component, reason)) =
                    self.validate_scalar_mismatch(&replay, dfa_accepts, origin, arena)
                {
                    return CoordinatorAction::StopWithBlocker { component, reason };
                }
                if let Some((_, ref pending_bytes, _, pending_scalar)) = self.pending_dfa_revision {
                    if pending_bytes.as_ref() == replay.word_bytes()
                        && pending_scalar == scalar_accepts
                    {
                        return CoordinatorAction::StopWithBlocker {
                            component: CoordinatorComponent::Coordinator,
                            reason: "prior DFA revision has not been installed yet",
                        };
                    }
                    if self.dfa_revisions >= self.budget.max_dfa_revisions {
                        return self.block(
                            CoordinatorComponent::DfaLearner,
                            "DFA revision budget exhausted",
                        );
                    }
                    return self.block(
                        CoordinatorComponent::Coordinator,
                        "additional validated mismatch arrived while prior DFA revision is pending",
                    );
                }
                if self.dfa_revisions >= self.budget.max_dfa_revisions {
                    return self.block(
                        CoordinatorComponent::DfaLearner,
                        "DFA revision budget exhausted",
                    );
                }
                // Check epoch capacity BEFORE spending a revision so pending_dfa_revision
                // can never become permanently uninstallable at an epoch cap.
                let inv_ok = self
                    .invariant_epoch
                    .checked_add(1)
                    .is_some_and(|v| v <= self.budget.max_invariant_epochs);
                let suf_ok = self
                    .suffix_epoch
                    .checked_add(1)
                    .is_some_and(|v| v <= self.budget.max_suffix_epochs);
                if !inv_ok || !suf_ok {
                    return self.block(
                        CoordinatorComponent::Coordinator,
                        "epoch budget exhausted; cannot authorize DFA revision",
                    );
                }
                self.dfa_revisions = self.dfa_revisions.saturating_add(1);
                self.pending_dfa_revision = Some((
                    word,
                    replay.word_bytes().into(),
                    replay_trace_id,
                    scalar_accepts,
                ));
                CoordinatorAction::ReviseFrozenDfa {
                    word,
                    replay_trace_id,
                    new_revision: self.dfa_revisions,
                }
            }
            RefinementRequest::MissingExperiment { states } => {
                // Reserve one suffix epoch whenever a DFA revision is pending.
                let reserve = u64::from(self.pending_dfa_revision.is_some());
                let fits = self
                    .suffix_epoch
                    .checked_add(1)
                    .and_then(|v| v.checked_add(reserve))
                    .is_some_and(|v| v <= self.budget.max_suffix_epochs);
                if !fits {
                    return self.block(
                        CoordinatorComponent::SignatureClassifier,
                        "suffix epoch budget exhausted",
                    );
                }
                self.suffix_epoch = self.suffix_epoch.saturating_add(1);
                CoordinatorAction::AddDistinguishingSuffix {
                    states,
                    new_suffix_epoch: self.suffix_epoch,
                }
            }
            RefinementRequest::CoordinateConflict { points } => {
                let reserve = u64::from(self.pending_dfa_revision.is_some());
                let fits = self
                    .invariant_epoch
                    .checked_add(1)
                    .and_then(|v| v.checked_add(reserve))
                    .is_some_and(|v| v <= self.budget.max_invariant_epochs);
                if !fits {
                    return self.block(
                        CoordinatorComponent::IceRefinement,
                        "invariant epoch budget exhausted",
                    );
                }
                self.invariant_epoch = self.invariant_epoch.saturating_add(1);
                CoordinatorAction::ExpandVocabularyOrPartition {
                    reason: "coordinate conflict between retained concrete points",
                    points: Some(points),
                    constraint: None,
                    new_invariant_epoch: self.invariant_epoch,
                }
            }
            RefinementRequest::RelationConflict { constraint } => {
                let reserve = u64::from(self.pending_dfa_revision.is_some());
                let fits = self
                    .invariant_epoch
                    .checked_add(1)
                    .and_then(|v| v.checked_add(reserve))
                    .is_some_and(|v| v <= self.budget.max_invariant_epochs);
                if !fits {
                    return self.block(
                        CoordinatorComponent::IceRefinement,
                        "invariant epoch budget exhausted",
                    );
                }
                self.invariant_epoch = self.invariant_epoch.saturating_add(1);
                CoordinatorAction::ExpandVocabularyOrPartition {
                    reason: "relational ICE conflict",
                    points: None,
                    constraint: Some(constraint),
                    new_invariant_epoch: self.invariant_epoch,
                }
            }
            RefinementRequest::SupportingInvariantFailure {
                obligation_id,
                cut_point: _,
                point_origin,
            } => {
                let reason = if point_origin.is_some_and(PointOrigin::is_poisoned) {
                    "poisoned arbitrary cut state triggers invariant refinement, not DFA relearning"
                } else {
                    "supporting invariant obligation failed; refine invariant"
                };
                self.bump_invariant(reason, Some(obligation_id))
            }
            RefinementRequest::ImplementationMismatch { mismatch } => {
                if let Err((component, reason)) =
                    self.validate_implementation_mismatch(&mismatch, arena)
                {
                    return CoordinatorAction::StopWithBlocker { component, reason };
                }
                let input_word = mismatch.word();
                let replay_trace_id = mismatch.trace_id();
                let word_bytes: Box<[u8]> = mismatch.word_bytes().into();
                self.open_discrepancy = Some((replay_trace_id, input_word, word_bytes.clone()));
                CoordinatorAction::PublishDiscrepancy {
                    replay_trace_id,
                    input_word,
                    word_bytes,
                }
            }
            RefinementRequest::ResourceFailure { component, reason } => {
                self.block(component, reason)
            }
        }
    }

    /// Replaces the frozen reference ONLY after a genuine DFA revision was
    /// authorized by `handle_request`. Rejects unauthorized calls, unchanged or
    /// retired DFA identities, replacements that fail to resolve the authorized
    /// witness word, and exhausted/overflowing epoch budgets.
    pub fn install_revised_reference(
        &mut self,
        new_reference: FrozenReference,
    ) -> Result<(), SealError> {
        let Some((_witness_word, ref witness_bytes, _trace_id, expected_scalar)) =
            self.pending_dfa_revision
        else {
            return Err(SealError::UnauthorizedRevision);
        };
        if new_reference.frozen().accepts(witness_bytes) != expected_scalar {
            return Err(SealError::WitnessUnresolved);
        }
        let new_id = new_reference.identity();
        if new_id == self.reference.identity() || self.retired_dfas.contains(&new_id) {
            return Err(SealError::DfaIdentityMismatch);
        }
        let next_inv = self
            .invariant_epoch
            .checked_add(1)
            .ok_or(SealError::EpochBudgetExhausted)?;
        let next_suf = self
            .suffix_epoch
            .checked_add(1)
            .ok_or(SealError::EpochBudgetExhausted)?;
        if next_inv > self.budget.max_invariant_epochs
            || next_suf > self.budget.max_suffix_epochs
        {
            return Err(SealError::EpochBudgetExhausted);
        }
        self.retired_dfas.insert(self.reference.identity());
        self.reference = new_reference;
        self.invariant_epoch = next_inv;
        self.suffix_epoch = next_suf;
        self.pending_dfa_revision = None;
        Ok(())
    }

    pub fn seal_if_closed(
        &self,
        relation: CandidateRelation,
        obligations: ObligationChecklist,
    ) -> Result<SealedSimulationPlan, SealError> {
        if let Some((component, reason)) = self.persistent_blocker {
            return Err(SealError::PersistentBlocker { component, reason });
        }
        if self.pending_dfa_revision.is_some() {
            return Err(SealError::PendingDfaRevision);
        }
        if let Some((trace_id, _, _)) = self.open_discrepancy {
            return Err(SealError::OpenDiscrepancy(trace_id));
        }
        if !relation.unclassified_is_bottom {
            return Err(SealError::UnclassifiedMustBeBottom);
        }
        if obligations.relation_digest != relation.digest() {
            return Err(SealError::ChecklistMismatch);
        }
        if relation.dfa != self.reference.identity() {
            return Err(SealError::DfaIdentityMismatch);
        }
        if relation.invariant_epoch != self.invariant_epoch
            || relation.suffix_epoch != self.suffix_epoch
        {
            return Err(SealError::StaleEpoch);
        }
        if obligations.unclassified_reachable > 0 {
            return Err(SealError::UnclassifiedReachable(
                obligations.unclassified_reachable,
            ));
        }
        if !obligations.entry_closed {
            return Err(SealError::OpenObligations("entry obligation open"));
        }
        if !obligations.transition_closed {
            return Err(SealError::OpenObligations("transition obligation open"));
        }
        if !obligations.exit_closed {
            return Err(SealError::OpenObligations("exit obligation open"));
        }
        if !obligations.progress_closed {
            return Err(SealError::OpenObligations("progress obligation open"));
        }
        Ok(SealedSimulationPlan {
            dfa: self.reference.identity(),
            scalar_theorem_id: self.reference.scalar_theorem_id(),
            invariant_epoch: self.invariant_epoch,
            suffix_epoch: self.suffix_epoch,
            dfa_revisions: self.dfa_revisions,
            relation,
        })
    }

    fn validate_scalar_witness(
        &self,
        replay: &VerifiedScalarReplay,
        dfa_accepts: bool,
        arena: &WordArena,
    ) -> Result<(), (CoordinatorComponent, &'static str)> {
        let Some(word_bytes) = arena.get(replay.word()) else {
            return Err((CoordinatorComponent::DfaLearner, "unknown witness word ID"));
        };
        if word_bytes != replay.word_bytes() {
            return Err((
                CoordinatorComponent::DfaLearner,
                "replay witness bytes do not match arena word",
            ));
        }
        if self.reference.frozen().accepts(word_bytes) != dfa_accepts {
            return Err((
                CoordinatorComponent::DfaLearner,
                "claimed DFA acceptance does not match frozen reference",
            ));
        }
        if replay.scalar_accepts() == dfa_accepts {
            return Err((
                CoordinatorComponent::DfaLearner,
                "claimed scalar/DFA mismatch agrees on acceptance",
            ));
        }
        Ok(())
    }

    fn validate_scalar_mismatch(
        &self,
        replay: &VerifiedScalarReplay,
        dfa_accepts: bool,
        origin: PointOrigin,
        arena: &WordArena,
    ) -> Result<(), (CoordinatorComponent, &'static str)> {
        if origin != PointOrigin::EntryReplay(replay.trace_id()) {
            return Err((
                CoordinatorComponent::DfaLearner,
                "entry replay trace ID does not match mismatch origin",
            ));
        }
        self.validate_scalar_witness(replay, dfa_accepts, arena)
    }

    fn validate_implementation_mismatch(
        &self,
        mismatch: &VerifiedPairedMismatch,
        arena: &WordArena,
    ) -> Result<(), (CoordinatorComponent, &'static str)> {
        let Some(word_bytes) = arena.get(mismatch.word()) else {
            return Err((
                CoordinatorComponent::ProofKernel,
                "unknown discrepancy witness word ID",
            ));
        };
        if word_bytes != mismatch.word_bytes() {
            return Err((
                CoordinatorComponent::ProofKernel,
                "discrepancy witness bytes do not match arena word",
            ));
        }
        if mismatch.scalar_accepts() == mismatch.candidate_accepts() {
            return Err((
                CoordinatorComponent::ProofKernel,
                "claimed implementation mismatch agrees on acceptance",
            ));
        }
        Ok(())
    }

    fn block(&mut self, component: CoordinatorComponent, reason: &'static str) -> CoordinatorAction {
        if self.persistent_blocker.is_none() {
            self.persistent_blocker = Some((component, reason));
        }
        CoordinatorAction::StopWithBlocker { component, reason }
    }

    fn bump_invariant(&mut self, reason: &'static str, obligation_id: Option<u64>) -> CoordinatorAction {
        let reserve = u64::from(self.pending_dfa_revision.is_some());
        let fits = self
            .invariant_epoch
            .checked_add(1)
            .and_then(|v| v.checked_add(reserve))
            .is_some_and(|v| v <= self.budget.max_invariant_epochs);
        if !fits {
            return self.block(
                CoordinatorComponent::IceRefinement,
                "invariant epoch budget exhausted",
            );
        }
        self.invariant_epoch = self.invariant_epoch.saturating_add(1);
        CoordinatorAction::RefineInvariant {
            reason,
            obligation_id,
            new_invariant_epoch: self.invariant_epoch,
        }
    }
}
