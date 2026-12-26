//! Primary typed Rust API for `custom_ir`.
//!
//! `ir-sdk` places orchestration, workspace scoping, target safety, and sealed
//! proof tokens behind a safe Rust library (`#![forbid(unsafe_code)]`). The
//! `custom-ir` CLI and its slim MCP server are thin front-ends over this crate.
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
//!
//! Wave 0 locks the core types and sealed proof authority in `ir-workbench`.
//! Higher-level domain modules (`inspect`, `index`, `patch`, `check`,
//! `compare`, `verify`, `lean`, `eval`, `concolic`, `live`) land in Waves 1-2.

#![forbid(unsafe_code)]

pub mod check;
pub mod compare;
pub mod error;
#[cfg(feature = "lean")]
pub mod lean;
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
pub use compare::{CompareObserve, CompareOutcome, CompareRequest, CompareSide, callee_saved_gprs};
pub use error::{Result, SdkError};
#[cfg(feature = "lean")]
pub use lean::{
    LeanExport, LeanExportOptions, LeanKernelStatus, LeanView, check_lean_source_with_kernel,
    check_with_lean_kernel, export_lean, export_lean_pair,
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
