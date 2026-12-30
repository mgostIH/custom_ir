//! Checked segment induction. A segment starts at entry or a fresh cut and
//! ends at the *first* successor cut or exit on each path. The graph supplies
//! the required edges independently of the executor's guarded results.
//!
//! The trusted adapter owns the program semantics, fresh live state (including
//! any ghost slots), and the common input domain. The kernel checks coverage,
//! initiation, preservation, progress and terminal assertions; solver unknown
//! and clipped executions are never proofs. Terms belong to one solver arena.
//! Evidence here is about those formulas, not authority to replace a machine
//! invocation, mint a receipt, or turn a cut countermodel into a replay.

mod algebra;
pub mod array_bridge;
mod binding;
mod budget;
mod check;
mod context;
mod contract;
mod cut;
mod diagnostic;
mod evidence;
pub mod export_v2;
mod expr;
pub mod frame_lemmas;
mod lemma;
mod linear;
mod logic;
mod measure;
mod memory;
mod monitor;
mod native;
mod phase;
mod plan;
mod procedure;
mod replay;
mod segment;
mod simulation;
pub mod slicing;
mod state;
mod summary;
mod telemetry;
#[cfg(test)]
mod tests;
mod transition;
pub mod vector;
pub mod w6_sequence;
pub mod w6_structure;
mod witness;

pub use binding::{CallBinding, CheckedInvocation, ImportActual};
pub use budget::{AttemptBudget, Exhaustion, Peaks, ProofProductionFailure, Work};
pub use check::{Checked, EvidenceKind, Execution, RawBindingScope, RawDischarge, RawEvidence};
pub use context::{ContextArena, ContextId, Judgment, ProofNodeId, ScopedFacts, Use};
pub use contract::{CheckedInhabitation, ContractPlan, EntryContract, InhabitationSeed};
pub use cut::{Annotation, Cut, Origin, Progress};
pub use diagnostic::{Classification, Diagnostic, ReplayWitness};
pub use evidence::{
    ContractKey, EnvironmentKey, EvidenceGrade, LiveReplayIdentity, ObservationKey, ProblemKey,
    SPINE_VERSION, ScopedEvidence, SemanticsProfile, SubjectKey, TerminationRequirement,
    UndefinedChoices,
};
pub use expr::{
    ArrayIndexWidth, BinderId, CheckedSubstitution, DeclId, ExprId, Lowering, RawArena,
    RawDeclaration, RawExprArena, RawKind, RawNode, RawOp, RawOwner, RawSort,
};
pub use lemma::{
    CheckedTermLemma, Direction, GuardedEquality, LemmaApplication, LemmaStatement,
    MachineBindings, MachineSlot, TheoremId, TypedParameter,
};
pub use linear::LinearMap;
pub use logic::{Clauses, ProvedUniversal, Universal};
pub use measure::Unsigned;
pub use memory::{Byte, Layout, Slice, Snapshot};
pub use monitor::{
    Consume, ObservationPolicy, StreamDomain, StreamInput, StreamMonitor, StreamPoint, StreamSpec,
};
pub use phase::{Boundary, Edge, Phase, PhaseGraph};
pub use plan::{
    LiveExpr, LiveViolation, Obligation, ObligationId, ObligationPlan, Partition, Partitioner,
    PremiseOccurrenceId, QueryId, QueryPlan, QueryPurpose, RawCover, RawGoal, RawInstance,
    RawObligation, RawObligationPlan, RawPremise, RawQuery, RawRole, SourceId, WitnessKind,
};
pub use procedure::{
    BoundarySlot, CheckedRawProcedure, CheckedStatement, Point, Procedure, RawAnnotation,
    RawProcedurePlan, RawStatement,
};
pub use replay::{CoupledReplay, OriginalReplay, QuantifiedReplayValidation, ReplayService};
pub use sat_smt::linear_bridge::BridgeLimit;
pub use sat_smt::{
    BvVal, CheckTelemetry, Gf2PackedDecline, Kind, LinearFallback, Solver, Sort, Term, Terms,
};
pub use segment::{Arm, Goal};
pub use simulation::{
    CheckedEquivalence, CheckedRefinement, CompositionError, ConsumeProof, EquivalenceProblem,
    compose_refinements,
};
pub use state::{GhostState, Map, State};
pub use summary::{CheckedSummary, Dependencies, Scope, TerminationStatus};
pub use telemetry::{
    QueryAttempt, QueryKind, QueryOutcome, QueryRun, QuerySite, QueryTelemetry,
    with_query_telemetry,
};
pub use transition::{OriginalEdge, TransitionDescription, TransitionEvidence};
pub use witness::{ExportSignature, GhostRole, ImportSignature, WitnessEnvironment};

pub(crate) use check::{Discharge, QueryBudget, query};
pub(crate) use phase::Product;
pub(crate) use segment::{Frontier, Segment};

/// Errors name graph indices, not machine PCs. A cycle lists the closing
/// vertex twice, so even a self-edge has an unambiguous witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    EmptyGraph,
    InvalidCut(usize),
    InvalidTarget { phase: usize, target: usize },
    InvalidBoundary(usize),
    UnreachablePhase(usize),
    UncutCycle(Vec<usize>),
    MovingStutter { phase: usize, side: usize },
    MissingEdge { phase: usize, arm: usize },
    UnexpectedEdge { phase: usize, arm: usize },
    PathBudget { phase: usize },
    MissingRank { from: usize, to: usize },
    RankArity,
    RankWidth,
    InvalidTerm,
    InvalidContext,
    InvalidTransition,
    Resource(Exhaustion),
    Footprint(String),
    AmbientAssertions,
    EmptyDomain(Origin),
    NarrowedDomain,
    IndexCapture,
    UnboundVariable(String),
    UnknownUniversal(String),
    OutOfBounds(String),
    DuplicateLabel(String),
    InvalidGhost(String),
    AbiMismatch,
    DependencyCycle(Vec<String>),
    MissingDependency(String),
    PartialDependency,
    ConditionalDependency,
    Unsupported(String),
    Diagnostic(Box<Diagnostic>),
    Refuted { from: Origin, goal: Goal },
    Solver(sat_smt::Reason),
}

impl From<Exhaustion> for Error {
    fn from(reason: Exhaustion) -> Self {
        Self::Resource(reason)
    }
}

impl From<sat_smt::Reason> for Error {
    fn from(reason: sat_smt::Reason) -> Self {
        Self::Solver(reason)
    }
}
