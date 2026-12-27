//! Convenience re-exports for `ir-sdk` programs and examples.

pub use crate::{
    check::{
        CheckBuilder, CheckReport, CheckResult, CheckVerdict, ConditionalClaim, IsaCheckOptions,
        IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict, IsaWitnesses,
        NonVacuousDispatch, Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryLimits, WitnessClaim,
    },
    compare::{
        CompareObserve, CompareOutcome, CompareRequest, CompareSide, callee_saved_gprs, compare_ir,
        expected_pinned_contract,
    },
    concolic::{
        ConcolicCase, ConcolicFailure, ConcolicIndirectTarget, ConcolicInputs, ConcolicLimits,
        ConcolicOutcome, ConcolicReport, ConcolicRequest, ConcolicSolverStats, ConcolicTarget,
        ConcolicTrap, GuestConcolicSpec, SearchLimitation, SeedBinding, SeedBindingKind,
        StandaloneConcolicSpec, VerifiedSeed, collect_limitations, execute_concolic,
        execute_concolic_ir, replay_seed_on_code, verify_seed_binding,
    },
    error::{Result, SdkError},
    eval::{
        EvalAllocatorSummary, EvalBufferSpec, EvalContract, EvalRequest, EvalResult, EvalStop,
        GuestEvalSpec, InspectedMemory, OwnedMemorySnapshot, OwnedScratchBuffer,
        SmtConcretizeReport, SmtConcretizeVerdict, SmtWitness, StandaloneIrEvalRequest, eval_ir,
        eval_ir_with_options, execute_eval,
    },
    index::{
        CallEdgeSummary, FunctionSummaryRow, IndexBuildOptions, N64BootInfo, SymbolHit,
        VerifiedBootRanges, XrefKind, XrefReport, XrefRow, XrefStrideGeometry, build_linked_index, query_xrefs,
    },
    inspect::{
        ByteSlice, CfgSummary, DisasmListing, DisasmRequest, EncodingChoice, IrListing,
        LiftedFunction, PseudoListing, ScopeChoice, SearchMode, SearchReport, SearchRequest,
        SliceDirection, SliceReport, SpecializeReport, WordFormat, WordsPreview,
    },
    patch::{
        AffectedSymbols, ExactPatchImpact, OwnedImpactFunction, OwnedImpactWidening, PatchImpact,
        WidenedPatchImpact, WideningReasons,
    },
    program::{Base, Code, CodeState, Patched, Program, Revision},
    target::{Elf64, Gba, GbaReg, MipsReg, N64, Pe64, Register, Target, X86Reg, X86Target},
    verify::ReceiptSession,
    view::{FuncRef, LiftDiscipline},
    workspace::{Workspace, WorkspaceOptions},
};
#[cfg(feature = "lean")]
pub use crate::lean::{
    LeanExport, LeanExportOptions, LeanKernelStatus, LeanView, check_lean_source_with_kernel,
    check_with_lean_kernel, export_lean, export_lean_pair,
};
#[cfg(feature = "cranelift")]
pub use crate::eval::{
    CraneliftParityReport, CraneliftParityStatus, eval_ir_with_cranelift_parity,
    eval_with_cranelift_parity,
};
#[cfg(feature = "live")]
pub use crate::live::{
    CloseOutcome, EvidenceError, GbaSaveRamInput, GbaStateInput, Gdb, GdbAttachConfig,
    GdbClosePolicy, GdbTargetSpec, KeysSource, Linux, LinuxDiffConfig, LinuxDiffOutcome,
    LinuxLaunchConfig, LiveBackend, LiveDiffEntry, LiveDiffKind, LiveDiffReport, Mgba,
    MgbaLaunchConfig, MgbaReplayScope, MutationOutcome, MutationScopeKind, RtcEpoch,
    SelectionRequest, Session, SessionEvent, SnapshotOutcome, StopOutcome, UntrustedProposal,
    WriteMemoryOutcome, WriteRegsOutcome,
};
pub use ir_workbench::claim::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ComparisonContract,
    ComparisonPremise, ConditionalEquivalence, EquivalenceRef, RelationalProofKind,
    RelationalVerdict as CompareVerdict, ReplayedDifference, SubjectScope,
};
