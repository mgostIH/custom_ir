#![doc = include_str!("../API.md")]
//!
//! # Compile-Time Soundness Guarantees
//!
//! Positive control (must compile cleanly):
//!
//! ```no_run
//! use std::path::Path;
//! use ir_sdk::prelude::*;
//!
//! fn check_positive(
//!     elf: &Path,
//!     rom: &Path,
//!     receipts: &Path,
//!     patch: PatchSet,
//!     gba_entry: ExecutionPc,
//!     closed: ClosedEquivalence,
//!     n64: &Program<N64>,
//! ) -> Result<()> {
//!     let prog = Program::<Elf64>::open_elf(elf)?;
//!     let _rev = prog.apply_patch(patch)?;
//!     let _rcpt = ReceiptSession::load_program(receipts, &prog, MxcsrPolicy::Checked);
//!     if let Ok(rcpt) = &_rcpt {
//!         let _chk_rcpt = prog.function_by_name("f")?.check().with_receipts(rcpt);
//!         let _cmp_both = prog
//!             .function_by_name("f")?
//!             .compare(prog.function_by_name("g")?)
//!             .with_receipts(Some(rcpt), None);
//!         let _cmp_l = prog
//!             .function_by_name("f")?
//!             .compare(prog.function_by_name("g")?)
//!             .with_left_receipts(rcpt);
//!         let _cmp_r = prog
//!             .function_by_name("f")?
//!             .compare(prog.function_by_name("g")?)
//!             .with_right_receipts(rcpt);
//!     }
//!     let _x86_ok = prog.function_by_name("f")?.eval().reg_u64(X86Reg::RAX, 1)?;
//!     let _bytes = prog.read_bytes_at(0x401000, ByteLen::new(8))?;
//!     let _gba = Program::<Gba>::open_gba(rom, None)?;
//!     let _gba_ok = _gba.function_at(gba_entry)?.eval().reg_u64(GbaReg::R0, 1)?;
//!     let _n64_ok = n64.fr0_function(0x8000_1000)?.check().assume_aligned_loads();
//!     let _pinned_ok = prog
//!         .function_by_name("f")?
//!         .compare_pinned(prog.function_by_name("g")?)
//!         .init_reg(X86Reg::RDI, 1)
//!         .observe_mapped_ram()
//!         .register(X86Reg::RAX);
//!     let _need_closed = |_: ClosedEquivalence| {};
//!     _need_closed(closed);
//!     Ok(())
//! }
//! ```
//!
//! ## Retained Soundness Checks (1–5)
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
//!     let _ = ReceiptSession::load_program(dir, rev, MxcsrPolicy::Checked);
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
//!
//! ## Round 88 Soundness Checks (6–17)
//!
//! 6. Calling `.assume_aligned_loads()` on an `Elf64` `CheckBuilder` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(prog: &Program<Elf64>) -> Result<()> {
//!     let _ = prog.function_by_name("f")?.check().assume_aligned_loads();
//!     Ok(())
//! }
//! ```
//!
//! 7. Calling `.assume_aligned_loads()` on concrete `EvalRequest` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(prog: &Program<N64>) -> Result<()> {
//!     let _ = prog.fr0_function(0x8000_1000)?.eval().assume_aligned_loads();
//!     Ok(())
//! }
//! ```
//!
//! 8. Pinned comparisons cannot mix SysV and Win64, even on the same ISA:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn bad(a: FuncRef<'_, Elf64, Base>, b: FuncRef<'_, Pe64, Base>) {
//!     let _ = a.compare_pinned(b);
//! }
//! ```
//!
//! 9. Patched comparisons cannot borrow base ELF call-site authority:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(a: FuncRef<'_, Elf64, Patched>, b: FuncRef<'_, Elf64, Base>) {
//!     let _ = a.compare_pinned(b).left_axioms(Default::default());
//! }
//! ```
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(a: FuncRef<'_, Elf64, Base>, b: FuncRef<'_, Elf64, Patched>) {
//!     let _ = a.compare_pinned(b).right_axioms(Default::default());
//! }
//! ```
//!
//! 10. Calling pinned-only `.init_reg(...)` on ordinary `CompareRequest` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(a: FuncRef<'_, Elf64, Base>, b: FuncRef<'_, Elf64, Base>) {
//!     let _ = a.compare(b).init_reg(X86Reg::RDI, 1);
//! }
//! ```
//!
//! 11. Calling ordinary `.with_receipts(...)` on `PinnedCompareRequest` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(a: FuncRef<'_, Elf64, Base>, b: FuncRef<'_, Elf64, Base>, rcpt: &ReceiptSession<'_>) {
//!     let _ = a.compare_pinned(b).with_receipts(Some(rcpt), None);
//! }
//! ```
//!
//! 12. Binding receipts to a `Patched` `CheckBuilder` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(f: FuncRef<'_, Elf64, Patched>, rcpt: &ReceiptSession<'_>) {
//!     let _ = f.check().with_receipts(rcpt);
//! }
//! ```
//!
//! 13. Calling raw `ReceiptSession::load` through `ir-sdk` fails to compile:
//!
//! ```compile_fail,E0599
//! use std::path::Path;
//! use ir_sdk::prelude::*;
//! fn bad(dir: &Path, prog: &Program<Elf64>) {
//!     let _ = ReceiptSession::load(dir, prog.image(), None, None, false);
//! }
//! ```
//!
//! 14. Importing removed `ir_sdk::eval::ImageIrInput` fails to compile:
//!
//! ```compile_fail,E0432
//! use ir_sdk::eval::ImageIrInput;
//! fn bad(_: ImageIrInput) {}
//! ```
//!
//! 15. Passing a bare `bool` instead of `MxcsrPolicy` fails to compile:
//!
//! ```compile_fail,E0308
//! use std::path::Path;
//! use ir_sdk::prelude::*;
//! fn bad(dir: &Path, prog: &Program<Elf64>) {
//!     let _ = ReceiptSession::load_program(dir, prog, false);
//! }
//! ```
//!
//! 16. Passing a bare `usize` where `ByteLen` is required fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn bad(prog: &Program<Elf64>) -> Result<()> {
//!     let _ = prog.read_bytes_at(0x401000, 16)?;
//!     Ok(())
//! }
//! ```
//!
//! 17. Passing `MipsReg::A0` to an `Elf64` function fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn bad(prog: &Program<Elf64>) -> Result<()> {
//!     let _ = prog.function_by_name("f")?.eval().reg_u64(MipsReg::A0, 1)?;
//!     Ok(())
//! }
//! ```
//!
//! ## Round 89 Dynamic Code D1 Soundness Checks (18–21)
//!
//! 18. Passing `FrozenCode<Elf64>` to `ReceiptSession::load_program` fails to compile:
//!
//! ```compile_fail,E0308
//! use std::path::Path;
//! use ir_sdk::prelude::*;
//! fn bad(dir: &Path, frozen: &FrozenCode<Elf64>) {
//!     let _ = ReceiptSession::load_program(dir, frozen, MxcsrPolicy::Checked);
//! }
//! ```
//!
//! 19. Calling `.image()` on `FrozenCode<Elf64>` fails to compile:
//!
//! ```compile_fail,E0599
//! use ir_sdk::prelude::*;
//! fn bad(frozen: &FrozenCode<Elf64>) {
//!     let _ = frozen.image();
//! }
//! ```
//!
//! 20. Passing `FrozenDecision` where `ProvedOnMachine` is required fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn need_machine(_: ProvedOnMachine) {}
//! fn bad(decision: FrozenDecision) {
//!     need_machine(decision);
//! }
//! ```
//!
//! 21. Mixing `GbaReg::R0` into `FrozenFuncRef<'_, Elf64>` fails to compile:
//!
//! ```compile_fail,E0308
//! use ir_sdk::prelude::*;
//! fn bad(func: FrozenFuncRef<'_, Elf64>, r0: GbaReg) {
//!     let _ = func.compare(func).register(r0);
//! }
//! ```

#![forbid(unsafe_code)]

pub mod blind;
pub mod challenge;
pub mod check;
pub mod compare;
pub mod concolic;
pub mod dynamic_exec;
pub mod emit;
pub mod error;
pub mod eval;
pub mod frozen;
pub mod index;
pub mod inspect;
#[cfg(feature = "lean")]
pub mod lean;
pub mod learn;
/// # Live Session Recipe (`ir_sdk::prelude::*` + `std` Only)
///
/// Recipe 3.6 from the crate reference (`API.md`), compiled when `feature = "live"` is enabled:
///
/// ```rust,no_run
/// use std::path::Path;
/// use ir_sdk::prelude::*;
///
/// fn patch_and_checkpoint(elf: &Path, rom: &Path, patch: PatchSet, mgba_cfg: &MgbaLaunchConfig) -> Result<()> {
///     // GDB RSP (`ir-gdb-adapter`) supports patch apply/revert (not reversible checkpoints).
///     let prog = Program::<Elf64>::open_elf(elf)?;
///     let rev = prog.apply_patch(patch)?;
///     let spec = GdbTargetSpec::from_elf(&prog, elf.to_path_buf())?;
///     // Use `Kill` on disposable targets so a non-`Applied` revert cannot detach with modified bytes.
///     let mut gdb_cfg = GdbAttachConfig::new("127.0.0.1:1234");
///     gdb_cfg.on_close = GdbClosePolicy::Kill;
///     let mut gdb = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &gdb_cfg)?;
///     let require_applied = |label: &str, outcome: MutationOutcome| -> Result<()> {
///         match outcome {
///             MutationOutcome::Applied { .. } => Ok(()),
///             MutationOutcome::NoOp { .. }
///             | MutationOutcome::MetadataOnly { .. }
///             | MutationOutcome::PreflightMismatch { .. }
///             | MutationOutcome::Partial { .. }
///             | MutationOutcome::Uncertain { .. } => {
///                 Err(SdkError::analysis(format!("{label} did not apply cleanly: {outcome:?}")))
///             }
///         }
///     };
///     require_applied("apply_revision", gdb.apply_revision(&rev)?)?;
///     require_applied("revert_to_base", gdb.revert_to_base()?)?;
///     let has_proposal = gdb.observations(SelectionRequest::default()).is_ok();
///     println!("effective={} has_proposal={}", gdb.effective_digest(), has_proposal);
///
///     // Headless mGBA supports session-owned reversible checkpoints.
///     let gba = Program::<Gba>::open_gba(rom, None)?;
///     let mut mgba = Session::<Gba, Mgba>::launch_mgba(&gba, rom, mgba_cfg)?;
///     let ck = mgba.checkpoint()?;
///     let _ = mgba.restore(&ck)?;
///     Ok(())
/// }
/// ```
///
/// # Live Compile-Time Soundness Guarantees
///
/// Positive control (must compile cleanly when `feature = "live"` is enabled):
///
/// ```no_run
/// use std::path::Path;
/// use ir_sdk::prelude::*;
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
/// fn bad(session: &mut Session<Elf64, Linux>) -> Result<()> {
///     let proposal = session.observations(SelectionRequest::default()).unwrap();
///     let _ = session.step()?;
///     let _keep_alive = proposal;
///     Ok(())
/// }
/// ```
///
/// 5. Constructing an opaque `Checkpoint` from raw fields fails to compile:
///
/// ```compile_fail,E0451
/// use ir_sdk::prelude::*;
/// fn bad(id: ir_protocol::CheckpointId) -> Checkpoint {
///     Checkpoint { owner: 1, id, token: 1 }
/// }
/// ```
#[cfg(feature = "live")]
pub mod live;
pub mod options;
pub mod opt;
pub mod patch;
pub mod prelude;
pub mod program;
pub mod standalone;
pub mod target;
pub mod verify;
pub mod view;
pub mod workspace;

pub use blind::{
    ARM_MANIFESTS, ArmManifest, BlindArm, BlindCliArgs, BlindEngineHook, BlindHookContext,
    BlindHookOutcome, BlindHookResult, BlindMetrics, BlindMilestone, BlindOutcome,
    BlindSpecError, BlindSubject, BlindSubmission, BlindTaskSpec, BlindTrack, BlindWitness,
    IncompleteReason, PAIRED_EDGES, SharingMode, TheoremScope, arm_manifest, run_blind_equiv,
    run_blind_equiv_with_hook,
};
pub use check::{
    AddressGuardPolicy, CheckBuilder, CheckReport, CheckResult, CheckVerdict, ConditionalClaim,
    IsaCheckOptions, IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict,
    IsaWitnesses, NonVacuousDispatch, Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryLimits,
    WitnessClaim,
};
pub use compare::{
    CompareObserve, CompareOutcome, CompareRequest, CompareSide, Observe, PinnedCompareRequest,
    PreparedPinned, callee_saved_gprs, compare_ir, expected_pinned_contract,
};
pub use concolic::{
    ConcolicCase, ConcolicFailure, ConcolicIndirectTarget, ConcolicInputs, ConcolicLimits,
    ConcolicOutcome, ConcolicReport, ConcolicRequest, ConcolicSolverStats, ConcolicTarget,
    ConcolicTrap, GuestConcolicSpec, SearchLimitation, SeedAlignment, SeedBinding, SeedBindingKind,
    SeedInitialData, StandaloneConcolicSpec, VerifiedSeed, collect_limitations, execute_concolic,
    execute_concolic_ir, replay_seed_on_code, verify_seed_binding,
};
pub use dynamic_exec::{
    DynamicCheckpoint, DynamicCursor, DynamicExec, DynamicExecBuilder, DynamicExecError,
    DynamicLimits, DynamicRun, DynamicStep, DynamicStop,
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
    SmtConcretizeReport, SmtConcretizeVerdict, SmtWitness, StandaloneIrEvalRequest, eval_image_ir,
    eval_ir, eval_ir_with_options, execute_eval,
};
pub use frozen::{
    AssumesFrozenFetchWindow, CodeSnapshot, FetchExtent, FrozenCheckBuilder, FrozenCheckReport,
    FrozenCheckResult, FrozenCode, FrozenCompareBuilder, FrozenCompareVerdict,
    FrozenConditionalClaim, FrozenConditionalEquivalence, FrozenDecision, FrozenDivergence,
    FrozenFuncRef, FrozenInconclusive, FrozenLift, FrozenLocalProof, FrozenProgramCompareBuilder, FrozenSpan,
    FrozenStatement, FrozenSubject, FrozenSubjectOptions, FrozenWitnessClaim,
    IncompleteInitialization, MaterializeBuilder, PlacementBinding, SNAPSHOT_LIFT_POLICY_VERSION,
    SnapshotDiscovery, SnapshotError, SnapshotKey, SnapshotLiftPolicy, SnapshotOrigin,
    SnapshotOriginView, materialize,
};
pub use index::{
    CallEdgeSummary, FunctionSummaryRow, IndexBuildOptions, N64BootInfo, SymbolHit,
    VerifiedBootRanges, XrefKind, XrefReport, XrefRow, XrefStrideGeometry, build_index,
    build_linked_index, callees_of, callers_of, find_symbols, list_functions, n64_boot_info,
    open_index, open_index_optional_cache, open_index_with_cache, query_xrefs, verify_boot_ranges,
};
pub use inspect::{
    ByteSlice, CfgBlockSummary, CfgSummary, DecodedWord, DisasmInst, DisasmListing,
    DisasmRequest, DisasmBuilder, EncodingChoice, IrListing, LiftedFunction, LiteralHit,
    PointerMatch, PseudoListing, ScopeChoice, SearchMode, SearchReport, SearchRequest,
    SliceDirection, SliceReport, SpecializeReport, TextSearch, WordFormat, WordsPreview,
};
#[cfg(feature = "lean")]
pub use lean::{
    LeanExport, LeanExportOptions, LeanKernelStatus, LeanView, check_lean_source_with_kernel,
    check_with_lean_kernel, export_lean, export_lean_pair,
};
#[cfg(feature = "live")]
pub use live::{
    Checkpoint, CloseOutcome, DiffAddrSpace, DiffMemSpan, ElfPlacementMode, EvidenceError,
    GbaSaveRamInput, GbaStateInput, Gdb, GdbAttachConfig, GdbClosePolicy, GdbProbeAddressMode,
    GdbProbeSpec, GdbTargetSpec, GdbVerificationPolicy, KeysSource, Linux, LinuxDiffConfig,
    LinuxDiffOutcome, LinuxLaunchConfig, LiveBackend, LiveDiffEntry, LiveDiffKind, LiveDiffReport,
    Mgba, MgbaLaunchConfig, MgbaReplayScope, MutationOutcome, MutationScopeKind,
    ObservedCode, RawCodeMutationSpan, RtcEpoch, SelectionRequest, Session, SessionEvent, SnapshotOutcome,
    StderrPolicy, StopOutcome, TransitionBaseline, UntrustedProposal, WriteMemoryOutcome,
    WriteRegsOutcome,
};
pub use options::{
    ByteLen, CalleePolicy, CaseSensitivity, GuestSpan, IsaEmitPolicy, LeanModuleFormat,
    LeanModuleOrigin, MxcsrPolicy, OverlayIdentityPolicy, PseudoStyle, ReplayStatus, ReportFormat,
    StackLayout,
};
pub use patch::{
    AffectedSymbols, ExactPatchImpact, OwnedImpactFunction, OwnedImpactWidening, PatchEdit,
    PatchImpact, PatchSet, WidenedPatchImpact, WideningReasons, analyze_patch_impact,
};
pub use program::{Base, Code, CodeState, Patched, Program, Revision};
pub use target::{
    Elf64, ExecutionPc, Gba, GbaReg, MipsReg, N64, Pe64, Register, Target, X86Reg, X86Target,
};
pub use verify::ReceiptSession;
pub use view::{FuncRef, LiftDiscipline};
pub use workspace::{
    ConflictPolicy, EditOp, OverlayProvenance, OverlayRevision, Workspace, WorkspaceOptions,
};

// Re-export sealed relational proof authority from `ir-workbench`.
pub use ir_workbench::claim::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ComparisonContract,
    ComparisonPremise, ConditionalEquivalence, EquivalenceRef, RelationalProofKind,
    RelationalVerdict as CompareVerdict, ReplayedDifference, SubjectScope,
};
