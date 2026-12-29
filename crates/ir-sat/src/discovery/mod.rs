//! Sibling residual-language discovery (`ObservationTable` $L^*$), frozen
//! DFA references, pair-product distinguishers, and 3-way reachability (§4a.2–4a.3, §4a.11, §5.14).
//!
//! Intentionally separate from the existing 4-cell machine learner in `crate::machine::learning`.
pub mod continuation;
pub mod dfa;
pub mod distinction;
pub mod membership;
pub mod observation_table;
pub mod reachability;
pub mod signature;
pub mod suffix;
pub mod word;

pub use dfa::{CandidateDfa, FrozenDfa, StateId, Utf8Reference, canonical_utf8_suffixes, strict_utf8_dfa};
pub use distinction::distinguishing_suffix;
pub use membership::{
    MembershipCache, MembershipKey, MembershipOutcome, ObservationKey, ProblemId, ResetKey,
    UndefinedReason,
};
pub use observation_table::{LearningBudget, LearningOutcome, ObservationTable, Signature};
pub use reachability::{
    ExclusionProof, ExclusionWitness, PhaseDomainKey, ReachabilityOutcome, ReachabilityQuery,
    bounded_reachability,
};
pub use continuation::{
    ContinuationInterface, ContinuationMemory, ExtraByteTreatment, FinishError, PaddingPolicy,
};
pub use signature::{SignatureClassifier, SignatureError, SignatureTable};
pub use suffix::{CertifiedContinuation, CompiledFinish, Experiment, FinishCompiler};
pub use word::{WordArena, WordId};
