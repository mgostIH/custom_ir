//! Sibling residual-language discovery (`ObservationTable` $L^*$), frozen
//! DFA references, pair-product distinguishers, and 3-way reachability (§4a.2–4a.3, §4a.11, §5.14).
//!
//! Intentionally separate from the existing 4-cell machine learner in `crate::machine::learning`.
pub mod continuation;
pub mod coordinator;
pub mod dfa;
pub mod distinction;
pub mod horn;
pub mod ice;
pub mod membership;
pub mod observation_table;
pub mod reachability;
pub mod refinement;
pub mod signature;
pub mod suffix;
pub mod vocabulary;
pub mod word;

pub use continuation::{
    ContinuationInterface, ContinuationMemory, ExtraByteTreatment, FinishError, PaddingPolicy,
};
pub use coordinator::{
    CoordinatorAction, CoordinatorBudget, CoordinatorComponent, FrozenDfaCoordinator,
    FrozenReference, ObligationChecklist, RefinementRequest, SealError, SealedSimulationPlan,
    VerifiedPairedMismatch, VerifiedScalarReplay,
};
pub use dfa::{CandidateDfa, FrozenDfa, StateId, Utf8Reference, canonical_utf8_suffixes, strict_utf8_dfa};
pub use distinction::distinguishing_suffix;
pub use horn::{
    CellId, FeatureKey, HornConfig, HornConflict, HornConflictKind, HornOutcome, HornPartition,
    HornReason, HornStep, select_separating_feature, solve_horn_partition,
};
pub use ice::{
    ActivationReason, BitSet, ConcretePoint, ConstraintStamp, ContextKey, DerivationStep,
    DfaIdentity, FeatureId, IceConstraint, IceConstraintId, IceConstraintStore, IceEdge, IceError,
    IceLimits, InputBlockId, PhaseKey, PointId, PointOrigin, PredicateRemoval, RemovalTrigger,
    Stage1Outcome, StoredConstraint, TransitionEvidence,
};
pub use membership::{
    MembershipCache, MembershipKey, MembershipOutcome, ObservationKey, ProblemId, ResetKey,
    UndefinedReason,
};
pub use observation_table::{LearningBudget, LearningOutcome, ObservationTable, Signature};
pub use reachability::{
    ExclusionProof, ExclusionWitness, PhaseDomainKey, ReachabilityOutcome, ReachabilityQuery,
    bounded_reachability,
};
pub use refinement::{
    CandidateRelation, DiscoveryBlocker, RefinementConfig, RelationMode, refine_stage1,
    refine_with_horn_and_widening,
};
pub use signature::{SignatureClassifier, SignatureError, SignatureTable};
pub use suffix::{CertifiedContinuation, CompiledFinish, Experiment, FinishCompiler};
pub use vocabulary::{GrammarTier, MAX_EXPR_DEPTH, PredicateExpr, VocabularyCatalog, WideningLimits};
pub use word::{WordArena, WordId};
