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
//! - [`eval`], [`concolic`]: concrete sandbox evaluation (with optional
//!   `cranelift` JIT parity) and concolic path/trap exploration with
//!   replay-verified concrete witnesses and explicit search limitations.
//! - [`live`]: feature-gated interactive runtime sessions over Linux `ptrace`,
//!   GDB RSP, and headless mGBA with compile-time backend and mutation safety.
//!
//! # Compile-Time Soundness Guarantees
//!
//! Positive control (must compile cleanly):
//!
//! ```no_run
//! use std::path::Path;
//! use ir_image::PatchSet;
//! use ir_sdk::prelude::*;
//!
//! fn check_positive(
//!     elf: &Path,
//!     rom: &Path,
//!     receipts: &Path,
//!     patch: PatchSet,
//!     gba_entry: arch_common::target::ExecutionPc,
//!     gba_r0: GbaReg,
//!     closed: ClosedEquivalence,
//! ) -> Result<()> {
//!     let prog = Program::<Elf64>::open_elf(elf)?;
//!     let _rev = prog.apply_patch(patch)?;
//!     let _rcpt = ReceiptSession::load_program(receipts, &prog, false);
//!     let _x86_ok = prog.function_by_name("f")?.eval().reg_u64(X86Reg::from_id(ir_core::ast::RegId(0)).unwrap(), 1)?;
//!     let _gba = Program::<Gba>::open_gba(rom, None)?;
//!     let _gba_ok = _gba.function_at(gba_entry)?.eval().reg_u64(gba_r0, 1)?;
//!     let _need_closed = |_: ClosedEquivalence| {};
//!     _need_closed(closed);
//!     Ok(())
//! }
//! ```
//!
//! 1. Passing `GbaReg` to an `Elf64` function fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn bad(prog: &Program<Elf64>, r0: GbaReg) -> Result<()> {
//!     let _ = prog.function_by_name("f")?.eval().reg_u64(r0, 1)?;
//!     Ok(())
//! }
//! ```
//!
//! 2. Loading a base-only receipt session against a patched `Revision<Elf64>` fails to compile:
//!
//! ```compile_fail,E0308
//! use std::path::Path;
//! use ir_sdk::prelude::*;
//! fn bad<'a>(dir: &Path, rev: &'a Revision<Elf64>) {
//!     let _ = ReceiptSession::load_program(dir, rev, false);
//! }
//! ```
//!
//! 3. Passing `ConditionalEquivalence` where `ClosedEquivalence` is required fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn need_closed(_: ClosedEquivalence) {}
//! fn bad(cond: ConditionalEquivalence) {
//!     need_closed(cond);
//! }
//! ```
//!
//! 4. Deserializing sealed `ClosedEquivalence` via `serde_json::from_str` fails to compile:
//!
//! ```compile_fail,E0277
//! use ir_sdk::ClosedEquivalence;
//! let _: ClosedEquivalence = serde_json::from_str("{}").unwrap();
//! ```
//!
//! 5. Deserializing sealed `NonVacuousDispatch` via `serde_json::from_str` fails to compile:
//!
//! ```compile_fail,E0277
//! use ir_sdk::NonVacuousDispatch;
//! let _: NonVacuousDispatch = serde_json::from_str("{}").unwrap();
//! ```

#![forbid(unsafe_code)]

pub mod check;
pub mod compare;
pub mod concolic;
pub mod error;
pub mod eval;
pub mod index;
pub mod inspect;
#[cfg(feature = "lean")]
pub mod lean;
/// # Live Compile-Time Soundness Guarantees
///
/// Positive control (must compile cleanly when `feature = "live"` is enabled):
///
/// ```no_run
/// use std::path::Path;
/// use ir_image::PatchSet;
/// use ir_sdk::prelude::*;
/// use ir_sdk::live::{Gdb, GdbAttachConfig, GdbTargetSpec, Linux, LinuxLaunchConfig, Mgba, MgbaLaunchConfig, SelectionRequest, Session};
///
/// fn check_live_positive(
///     elf: &Path,
///     rom: &Path,
///     patch: PatchSet,
///     linux_cfg: &LinuxLaunchConfig,
///     mgba_cfg: &MgbaLaunchConfig,
///     gdb_spec: &GdbTargetSpec,
///     gdb_cfg: &GdbAttachConfig,
/// ) -> Result<()> {
///     let prog = Program::<Elf64>::open_elf(elf)?;
///     let rev = prog.apply_patch(patch)?;
///     let gba = Program::<Gba>::open_gba(rom, None)?;
///     let mut linux = Session::<Elf64, Linux>::launch_linux(&prog, elf, linux_cfg)?;
///     let proposal = linux.observations(SelectionRequest::default());
///     let _ = proposal;
///     let _ = linux.step()?;
///     let _mgba = Session::<Gba, Mgba>::launch_mgba(&gba, rom, mgba_cfg)?;
///     let mut gdb = Session::<Elf64, Gdb>::attach_gdb(&prog, gdb_spec, gdb_cfg)?;
///     let _ = gdb.apply_revision(&rev)?;
///     Ok(())
/// }
/// ```
///
/// 1. Launching mGBA (`RtcEpoch` / `KeysSource`) on `Elf64` fails to compile:
///
/// ```compile_fail,E0599
/// use std::path::Path;
/// use ir_sdk::prelude::*;
/// use ir_sdk::live::{Mgba, MgbaLaunchConfig, Session};
/// fn bad(prog: &Program<Elf64>, p: &Path, cfg: &MgbaLaunchConfig) -> Result<()> {
///     let _ = Session::<Elf64, Mgba>::launch_mgba(prog, p, cfg)?;
///     Ok(())
/// }
/// ```
///
/// 2. Calling Linux `ptrace` launch on `Pe64` fails to compile:
///
/// ```compile_fail,E0599
/// use std::path::Path;
/// use ir_sdk::prelude::*;
/// use ir_sdk::live::{Linux, LinuxLaunchConfig, Session};
/// fn bad(prog: &Program<Pe64>, p: &Path, cfg: &LinuxLaunchConfig) -> Result<()> {
///     let _ = Session::<Pe64, Linux>::launch_linux(prog, p, cfg)?;
///     Ok(())
/// }
/// ```
///
/// 3. Calling `apply_revision` on a non-GDB `Session<Elf64, Linux>` fails to compile:
///
/// ```compile_fail,E0599
/// use ir_sdk::prelude::*;
/// use ir_sdk::live::{Linux, Session};
/// fn bad(session: &mut Session<Elf64, Linux>, rev: &Revision<Elf64>) -> Result<()> {
///     let _ = session.apply_revision(rev)?;
///     Ok(())
/// }
/// ```
///
/// 4. Stepping a live `Session` while holding a live `UntrustedProposal<'_>` fails to compile:
///
/// ```compile_fail,E0499
/// use ir_sdk::prelude::*;
/// use ir_sdk::live::{Linux, SelectionRequest, Session};
/// fn bad(session: &mut Session<Elf64, Linux>) -> Result<()> {
///     let proposal = session.observations(SelectionRequest::default()).unwrap();
///     let _ = session.step()?;
///     let _keep_alive = proposal;
///     Ok(())
/// }
/// ```
#[cfg(feature = "live")]
pub mod live;
pub mod options;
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
pub use concolic::{
    ConcolicCase, ConcolicFailure, ConcolicIndirectTarget, ConcolicInputs, ConcolicLimits,
    ConcolicOutcome, ConcolicReport, ConcolicRequest, ConcolicSolverStats, ConcolicTarget,
    ConcolicTrap, GuestConcolicSpec, SearchLimitation, SeedBinding, SeedBindingKind,
    StandaloneConcolicSpec, VerifiedSeed, collect_limitations, execute_concolic,
    execute_concolic_ir, replay_seed_on_code, verify_seed_binding,
};
pub use error::{Result, SdkError};
#[cfg(feature = "cranelift")]
pub use eval::{
    CraneliftParityReport, CraneliftParityStatus, eval_ir_with_cranelift_parity,
    eval_with_cranelift_parity,
};
pub use eval::{
    EvalAllocatorSummary, EvalBufferSpec, EvalContract, EvalRequest, EvalResult, EvalStop,
    GuestEvalSpec, InspectedMemory, OwnedMemorySnapshot, OwnedScratchBuffer,
    SmtConcretizeReport, SmtConcretizeVerdict, SmtWitness, StandaloneIrEvalRequest, eval_ir,
    eval_ir_with_options, execute_eval,
};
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
pub use options::{
    ByteLen, CalleePolicy, CaseSensitivity, GuestSpan, IsaEmitPolicy, LeanModuleFormat,
    LeanModuleOrigin, MxcsrPolicy, OverlayIdentityPolicy, PseudoStyle, ReplayStatus, ReportFormat,
    StackLayout,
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
