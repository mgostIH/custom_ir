//! Primary typed Rust API for `custom_ir`.
//!
//! `ir-sdk` places orchestration, workspace scoping, target safety, and sealed
//! proof tokens behind a safe Rust library (`#![forbid(unsafe_code)]`).
//!
//! # Core Types
//!
//! - [`target`]: sealed zero-sized target markers ([`Elf64`], [`Pe64`], [`Gba`],
//!   [`N64`]), shared [`X86Target`], and architecture-scoped register types.
//! - [`program`]: [`Code<T, K>`] with aliases [`Program<T>`] (`Base`) and
//!   [`Revision<T>`] (`Patched`), rejecting empty patch sets.
//! - [`view`]: context-preserving [`FuncRef<'a, T, K>`] handles and explicit
//!   lifting disciplines.
//! - [`workspace`]: generation-scoped [`Workspace<'a, T>`] openings with atomic
//!   overlay transactions that never become semantic premises.
//! - [`inspect`], [`index`], [`patch`]: image inspection, indexing, N64 boot
//!   verification, and sealed patch-impact reporting.
//! - [`check`], [`compare`], [`verify`], [`lean`]: property/ISA checks, sealed
//!   relational comparisons, receipt verification, and feature-gated Lean export.
//! - [`live`]: feature-gated interactive runtime sessions over Linux `ptrace`,
//!   GDB RSP, and headless mGBA with compile-time backend and mutation safety.
//!
//! Execution (`eval`, `concolic`) lands alongside Wave 2.

#![forbid(unsafe_code)]

pub mod check;
pub mod compare;
pub mod error;
pub mod index;
pub mod inspect;
#[cfg(feature = "lean")]
pub mod lean;
#[cfg(feature = "live")]
pub mod live;
pub mod patch;
pub mod prelude;
pub mod program;
pub mod target;
pub mod verify;
pub mod view;
pub mod workspace;

pub use check::{
    CheckBuilder, CheckReport, CheckResult, CheckVerdict, ConditionalClaim, IsaCheckOptions,
    IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict, IsaWitnesses,
    NonVacuousDispatch, Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryLimits, WitnessClaim,
};
pub use compare::{
    CompareObserve, CompareOutcome, CompareRequest, CompareSide, callee_saved_gprs, compare_ir,
    expected_pinned_contract,
};
pub use error::{Result, SdkError};
pub use index::{
    CallEdgeSummary, FunctionSummaryRow, IndexBuildOptions, N64BootInfo, SymbolHit,
    VerifiedBootRanges, XrefKind, XrefReport, XrefRow, XrefStrideGeometry, build_linked_index, query_xrefs,
};
pub use inspect::{
    ByteSlice, CfgBlockSummary, CfgSummary, DecodedWord, DisasmInst, DisasmListing,
    DisasmRequest, EncodingChoice, IrListing, LiftedFunction, LiteralHit, PointerMatch,
    PseudoListing, ScopeChoice, SearchMode, SearchReport, SearchRequest, SliceDirection,
    SliceReport, SpecializeReport, WordFormat, WordsPreview,
};
#[cfg(feature = "lean")]
pub use lean::{
    LeanExport, LeanExportOptions, LeanKernelStatus, LeanView, check_lean_source_with_kernel,
    check_with_lean_kernel, export_lean, export_lean_pair,
};
#[cfg(feature = "live")]
pub use live::{
    CloseOutcome, EvidenceError, GbaSaveRamInput, GbaStateInput, Gdb, GdbAttachConfig,
    GdbClosePolicy, GdbTargetSpec, KeysSource, Linux, LinuxDiffConfig, LinuxDiffOutcome,
    LinuxLaunchConfig, LiveBackend, LiveDiffEntry, LiveDiffKind, LiveDiffReport, Mgba,
    MgbaLaunchConfig, MgbaReplayScope, MutationOutcome, MutationScopeKind, RtcEpoch,
    SelectionRequest, Session, SessionEvent, SnapshotOutcome, StopOutcome, UntrustedProposal,
    WriteMemoryOutcome, WriteRegsOutcome,
};
pub use patch::{
    AffectedSymbols, ExactPatchImpact, OwnedImpactFunction, OwnedImpactWidening, PatchImpact,
    WidenedPatchImpact, WideningReasons,
};
pub use program::{Base, Code, CodeState, Patched, Program, Revision};
pub use target::{Elf64, Gba, GbaReg, MipsReg, N64, Pe64, Register, Target, X86Reg, X86Target};
pub use verify::ReceiptSession;
pub use view::{FuncRef, LiftDiscipline};
pub use workspace::{Workspace, WorkspaceOptions};

// Re-export sealed relational proof authority from `ir-workbench`.
pub use ir_workbench::claim::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ComparisonContract,
    ComparisonPremise, ConditionalEquivalence, EquivalenceRef, RelationalProofKind,
    RelationalVerdict as CompareVerdict, ReplayedDifference, SubjectScope,
};
