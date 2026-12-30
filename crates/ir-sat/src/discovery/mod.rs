//! Sibling residual-language discovery (`ObservationTable` $L^*$), frozen
//! DFA references, pair-product distinguishers, and 3-way reachability (§4a.2–4a.3, §4a.11, §5.14).
//!
//! Intentionally separate from the existing 4-cell machine learner in `crate::machine::learning`.
pub mod blind_engines;
pub mod blind_export;
pub mod continuation;
pub mod coordinator;
pub mod correlation;
pub mod dfa;
pub mod distinction;
pub mod evidence_bus;
pub mod fingerprints;
pub mod horn;
pub mod ice;
pub mod membership;
pub mod monoid;
pub mod observation_table;
pub mod portfolio;
pub mod reachability;
pub mod refinement;
pub mod scheduler;
pub mod signature;
pub mod suffix;
pub mod vocabulary;
pub mod word;

pub use blind_engines::{
    BlindEngineConfig, BlindEngineContext, BlindEngineMetrics, BlindEngineReport,
    BlindEngineStatus, CorrelationInput, ContinuationSpec, EvidenceKey, IceHornInput,
    ResidualInput, ScheduledProbe, ScopedEvidenceBus, SharingMode, StreamObligation,
    run_advanced_engines, run_scheduler_probes,
};
pub use blind_export::{
    ExportClassification, PacketGrade, try_export_and_verify_standalone, verify_packet_standalone,
};
pub use continuation::{
    ContinuationInterface, ContinuationMemory, ExtraByteTreatment, FinishError, PaddingPolicy,
};
pub use coordinator::{
    CoordinatorAction, CoordinatorBudget, CoordinatorComponent, FrozenDfaCoordinator,
    FrozenReference, ObligationChecklist, RefinementRequest, SealError, SealedSimulationPlan,
    VerifiedPairedMismatch, VerifiedScalarReplay,
};
pub use correlation::{DiagnosticFeature, FailureSignature, FeatureColumn, Remedy, RepairCost};
pub use dfa::{CandidateDfa, FrozenDfa, StateId, Utf8Reference, canonical_utf8_suffixes, strict_utf8_dfa};
pub use distinction::distinguishing_suffix;
pub use evidence_bus::{
    Evidence, EvidenceId, EvidenceScope, EvidenceStore, EvidenceView, ExperimentScope, Retention,
    ScopedExclusionProof,
};
pub use fingerprints::{AffineFit, Algebra, DifferentialProbe, HankelCache, LawSample, WordWidth};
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
pub use monoid::{SummaryAction, probe_action};
pub use observation_table::{LearningBudget, LearningOutcome, ObservationTable, Signature};
pub use portfolio::{
    AffineFamily, CandidateKey, Compatibility, DiscoveryReport, ExpectedProblem, HypothesisFamily,
    LawFailure, ObligationPlan, ProbeBatch, ProbeBudget, Proposal, ProposalBatch, ProposalError,
};
pub use reachability::{
    ExclusionProof, ExclusionWitness, PhaseDomainKey, ReachabilityOutcome, ReachabilityQuery,
    bounded_reachability,
};
pub use refinement::{
    CandidateRelation, DiscoveryBlocker, RefinementConfig, RelationMode, refine_stage1,
    refine_with_horn_and_widening,
};
pub use scheduler::{BatchProfile, Ledger, Resource, Scheduler, Work, WorkResult, WorkUnit};
pub use signature::{SignatureClassifier, SignatureError, SignatureTable};
pub use suffix::{CertifiedContinuation, CompiledFinish, Experiment, FinishCompiler, IoFinish, IoSymbols};
pub use vocabulary::{GrammarTier, MAX_EXPR_DEPTH, PredicateExpr, VocabularyCatalog, WideningLimits};
pub use word::{WordArena, WordId};
