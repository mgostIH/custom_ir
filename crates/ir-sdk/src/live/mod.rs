//! Live runtime sessions over Linux `ptrace`, GDB RSP, and headless mGBA.
//!
//! # Key Guarantees
//!
//! - [`Session<T, B>`] binds a concrete [`Target`] to a
//!   sealed [`LiveBackend`] ([`Linux`], [`Gdb`], or [`Mgba`]).
//! - [`Session::observations`] borrows `&mut self` for the lifetime of the
//!   returned [`UntrustedProposal<'_>`], preventing stepping, running, or patch
//!   mutation while observations are live.
//! - Live patch application (`apply_revision`) exists only on
//!   `Session<T, Gdb>`.
//! - Local `ptrace` launch (`launch_linux`) exists only on
//!   `Session<Elf64, Linux>`.
//! - Checked [`RtcEpoch`] (`946_684_800..=4_030_862_011`), mutually exclusive
//!   [`KeysSource`], [`GbaSaveRamInput`], and [`GbaStateInput`] exist only on
//!   mGBA/GBA launches.
//! - Optional `gba-replay` helpers verify captured mGBA traces and solve
//!   Emerald button branches via `gba-replay` and `emerald-save`.

pub mod capture;
pub mod gdb;
pub mod linux;
pub mod mgba;
pub mod observe;
pub mod process;
pub mod session;

pub use ir_protocol::{Coord, StopReason};
pub use ir_runtime::engines::DifferentialReport;

pub use capture::{
    AddrSpan, CapturedSpan, CodeRange, CodeSnapshotRequest, CodeSpanKind, CoverageBitmap,
    CoverageDelta, CoverageHit, CoverageKind, CoverageWindow, DirtyRegion, Epoch, IrpbVersion,
    Mapping, MappingBatch, MappingChange, MappingEvent, MappingJournal, MappingPermissions,
    ObservedCode, PriorMapping, SharingEvidence, diff_coverage,
};

pub use gdb::{
    DEFAULT_GDB_TIMEOUT_MS, GDB_INTERRUPT_CUSHION_MS, GdbAttachConfig, GdbClosePolicy,
    GdbExecSpan, GdbPatchOverlay, GdbProbeAddressMode, GdbProbeSpec, GdbTargetSpec,
    GdbVerificationPolicy, MAX_ARGV_PATCH_BYTES, MAX_GDB_TIMEOUT_MS, MIN_GDB_TIMEOUT_MS,
    TransitionBaseline, bounded_gdb_timeout, is_loopback_endpoint,
};
pub use linux::{
    DiffAddrSpace, DiffMemSpan, ElfPlacementMode, LinuxDiffConfig, LinuxDiffOutcome,
    LinuxLaunchConfig, build_elf_contract, parse_elf64_load_spans, validate_linux_arguments,
    verify_runtime_mappings,
};
pub use mgba::{
    DEFAULT_GBA_STEPS, DEFAULT_GBA_TIMEOUT_MS, GbaSaveRamInput, GbaStateInput, KeysSource,
    MAX_GBA_BOOT_FRAMES, MAX_GBA_KEYS_FILE_BYTES, MAX_GBA_SAVE_BYTES, MAX_GBA_STATE_BYTES,
    MAX_GBA_TIMEOUT_MS, MgbaLaunchConfig, MgbaReplayScope, RTC_EPOCH_MAX, RTC_EPOCH_MIN,
    RTC_EPOCH_RANGE, RtcEpoch, adapter_command, parse_gba_key_mask,
};
#[cfg(feature = "gba-replay")]
pub use mgba::{
    EmeraldButtonSolution, GbaReplayStats, solve_emerald_button_branch,
    verify_emerald_button_counterfactual, verify_gba_trace,
};
pub use process::{
    GDB_ADAPTER, GDB_ADAPTER_ENV, LINUX_ADAPTER, LINUX_ADAPTER_ENV, MGBA_ADAPTER, MGBA_ADAPTER_ENV,
    ReapReport, StderrPolicy, locate_linux_adapter, locate_named, read_no_symlink_regular_file,
    validate_no_symlink_regular_file,
};
pub use session::{
    Checkpoint, CloseOutcome, Gdb, InterruptOutcome, Linux, LiveBackend, LiveDiffEntry,
    LiveDiffKind, LiveDiffReport, MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_EVENTS, MAX_HISTORY_BYTES,
    MAX_MEM_READ_BYTES, MAX_PREFLIGHT_SPANS_PER_BATCH, MAX_PROBES, MAX_RAW_CODE_MUTATION_SPANS,
    MAX_REGS_PER_OP, MAX_REVISION_HISTORY, MAX_SESSIONS, MAX_STEPS, MAX_TIMEOUT_MS,
    MAX_WRITE_RUNS_PER_BATCH, Mgba, MutationOutcome, MutationScopeKind, PatchTransitionRun,
    RawCodeMutationSpan, RevisionRecord, RevisionRecordStatus, Session, SessionEvent,
    SessionProbeKind, SnapshotOutcome, StopOutcome, WriteMemoryOutcome, WriteRegsOutcome,
    active_patch_byte_map, base_exec_slices, compute_patch_transition_runs_with_raw, decode_hex,
    default_context, hex_bytes, is_fatal_transport_error, parse_reg_name, parse_write_regs,
    runtime_exec_expected_bytes,
};

pub use ir_workbench::evidence::{
    EvidenceError, ExcludedOccurrence, Exclusion, ObservedDispatch, OwnerSource, SelectionRequest,
    UntrustedProposal,
};
