//! Convenience re-exports for `ir-sdk` programs and examples.

pub use crate::{
    check::{
        AddressGuardPolicy, CheckBuilder, CheckReport, CheckResult, CheckVerdict, ConditionalClaim,
        IsaCheckOptions, IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict,
        IsaWitnesses, NonVacuousDispatch, Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryLimits,
        WitnessClaim,
    },
    compare::{
        CompareObserve, CompareOutcome, CompareRequest, CompareSide, Observe, PinnedCompareRequest,
        PreparedPinned, callee_saved_gprs, compare_ir, expected_pinned_contract,
    },
    concolic::{
        ConcolicCase, ConcolicFailure, ConcolicIndirectTarget, ConcolicInputs, ConcolicLimits,
        ConcolicOutcome, ConcolicReport, ConcolicRequest, ConcolicSolverStats, ConcolicTarget,
        ConcolicTrap, GuestConcolicSpec, SearchLimitation, SeedAlignment, SeedBinding,
        SeedBindingKind, SeedInitialData, StandaloneConcolicSpec, VerifiedSeed,
        collect_limitations, execute_concolic, execute_concolic_ir, replay_seed_on_code,
        verify_seed_binding,
    },
    error::{Result, SdkError},
    eval::{
        EvalAllocatorSummary, EvalBufferSpec, EvalContract, EvalRequest, EvalResult, EvalStop,
        GuestEvalSpec, InspectedMemory, OwnedMemorySnapshot, OwnedScratchBuffer,
        SmtConcretizeReport, SmtConcretizeVerdict, SmtWitness, StandaloneIrEvalRequest,
        eval_image_ir, eval_ir, eval_ir_with_options, execute_eval,
    },
    frozen::{
        AssumesFrozenFetchWindow, CodeSnapshot, FetchExtent, FrozenCheckBuilder, FrozenCheckReport,
        FrozenCheckResult, FrozenCode, FrozenCompareBuilder, FrozenCompareVerdict,
        FrozenConditionalClaim, FrozenConditionalEquivalence, FrozenDecision, FrozenDivergence,
        FrozenFuncRef, FrozenInconclusive, FrozenLift, FrozenLocalProof,
        FrozenProgramCompareBuilder, FrozenSpan, FrozenStatement, FrozenSubject, FrozenSubjectOptions,
        FrozenWitnessClaim, IncompleteInitialization, MaterializeBuilder, PlacementBinding,
        SNAPSHOT_LIFT_POLICY_VERSION, SnapshotDiscovery, SnapshotError, SnapshotKey,
        SnapshotLiftPolicy, SnapshotOrigin, SnapshotOriginView, materialize,
    },
    index::{
        CallEdgeSummary, FunctionSummaryRow, IndexBuildOptions, N64BootInfo, SymbolHit,
        VerifiedBootRanges, XrefKind, XrefReport, XrefRow, XrefStrideGeometry, build_index,
        build_linked_index, callees_of, callers_of, find_symbols, list_functions, n64_boot_info,
        open_index, open_index_optional_cache, open_index_with_cache, query_xrefs,
        verify_boot_ranges,
    },
    inspect::{
        ByteSlice, CfgSummary, DisasmBuilder, DisasmListing, DisasmRequest, EncodingChoice,
        IrListing, LiftedFunction, PseudoListing, ScopeChoice, SearchMode, SearchReport,
        SearchRequest, SliceDirection, SliceReport, SpecializeReport, TextSearch, WordFormat,
        WordsPreview,
    },
    options::{
        ByteLen, CalleePolicy, CaseSensitivity, GuestSpan, IsaEmitPolicy, LeanModuleFormat,
        LeanModuleOrigin, MxcsrPolicy, OverlayIdentityPolicy, PseudoStyle, ReplayStatus,
        ReportFormat, StackLayout,
    },
    patch::{
        AffectedSymbols, ExactPatchImpact, OwnedImpactFunction, OwnedImpactWidening, PatchEdit,
        PatchImpact, PatchSet, WidenedPatchImpact, WideningReasons, analyze_patch_impact,
    },
    program::{Base, Code, CodeState, Patched, Program, Revision},
    target::{
        Elf64, ExecutionPc, Gba, GbaReg, MipsReg, N64, Pe64, Register, Target, X86Reg, X86Target,
    },
    verify::ReceiptSession,
    view::{FuncRef, LiftDiscipline},
    workspace::{
        ConflictPolicy, EditOp, OverlayProvenance, OverlayRevision, Workspace, WorkspaceOptions,
    },
};
#[cfg(feature = "cranelift")]
pub use crate::eval::{
    CraneliftParityReport, CraneliftParityStatus, eval_ir_with_cranelift_parity,
    eval_with_cranelift_parity,
};
#[cfg(feature = "lean")]
pub use crate::lean::{
    LeanExport, LeanExportOptions, LeanKernelStatus, LeanView, check_lean_source_with_kernel,
    check_with_lean_kernel, export_lean, export_lean_pair,
};
#[cfg(feature = "live")]
pub use crate::live::{
    Checkpoint, CloseOutcome, DiffAddrSpace, DiffMemSpan, ElfPlacementMode, EvidenceError,
    GbaSaveRamInput, GbaStateInput, Gdb, GdbAttachConfig, GdbClosePolicy, GdbProbeAddressMode,
    GdbProbeSpec, GdbTargetSpec, GdbVerificationPolicy, KeysSource, Linux, LinuxDiffConfig,
    LinuxDiffOutcome, LinuxLaunchConfig, LiveBackend, LiveDiffEntry, LiveDiffKind, LiveDiffReport,
    Mgba, MgbaLaunchConfig, MgbaReplayScope, MutationOutcome, MutationScopeKind,
    ObservedCode, RawCodeMutationSpan, RtcEpoch, SelectionRequest, Session, SessionEvent, SnapshotOutcome,
    StderrPolicy, StopOutcome, TransitionBaseline, UntrustedProposal, WriteMemoryOutcome,
    WriteRegsOutcome,
};
pub use ir_workbench::claim::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ComparisonContract,
    ComparisonPremise, ConditionalEquivalence, EquivalenceRef, RelationalProofKind,
    RelationalVerdict as CompareVerdict, ReplayedDifference, SubjectScope,
};
