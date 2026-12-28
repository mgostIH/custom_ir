//! Typed interactive runtime sessions (`Session<T, B>`), journaled event
//! retention, honest mutation outcomes, and evidence extraction.
//!
//! # Compile-Time Safety Guarantees
//!
//! - [`LiveBackend`] is sealed to [`Linux`], [`Gdb`], and [`Mgba`].
//! - [`Session::observations`] borrows `&mut self` for the lifetime of the
//!   returned [`UntrustedProposal<'_>`], preventing callers from calling
//!   [`Session::step`], [`Session::run`], or `apply_revision` while the
//!   proposal is alive.
//! - Live code revision mutation (`apply_revision`) is implemented only on
//!   `Session<T, Gdb>`.
//! - Launching a local ELF under Linux `ptrace` is implemented only on
//!   `Session<Elf64, Linux>`.
//! - GBA RTC epoch, key schedules, save RAM, and input save-state options exist
//!   only on `Session<Gba, Mgba>`.

use std::{
    collections::{BTreeMap, VecDeque},
    fmt,
    marker::PhantomData,
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_core::ast::RegId;
use ir_image::{
    AdmissionPolicy, AdmittedImage, ImageBytes, ImageSource, PatchSet, PlacementRequest, RevisionId,
};
use ir_protocol::{
    AddrSpan, AttestationReport, Bits, CheckpointId, CodeGeneration, Completeness, Coord,
    Epoch, EventPayload, EvidenceLevel, ImageContract, LoadedObject, MemSpanQuery, MutableMachine,
    ObservableMachine, PartialState, Placement, ProbeId, ProbeMode, ProbeSpec,
    ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason,
    StopReport, TargetAddr, ThreadInfo, Trigger, TruncationReason, truncate_attestation_detail,
    validate_thread_id,
};
use ir_runtime::journal::{
    BranchId, EventJournal, Gap, MutationScope, Sequence, SessionId, SnapshotId, inventory_bytes,
};
use ir_workbench::evidence::{
    EvidenceError, SelectionRequest, UntrustedProposal, propose_attributed, select,
};

#[cfg(unix)]
use super::process::AdapterProcess;
#[cfg(feature = "live")]
use super::mgba::MgbaReplayScope;
use crate::{
    error::{Result, SdkError},
    program::{Program, Revision},
    target::Target,
};

/// Maximum number of concurrent interactive runtime sessions per manager.
pub const MAX_SESSIONS: usize = 4;
/// Maximum retained byte budget per session journal (64 MiB).
pub const MAX_HISTORY_BYTES: usize = 64 * 1024 * 1024;
/// Maximum bytes accepted by a single memory read, write, or watch span.
pub const MAX_MEM_READ_BYTES: u32 = 65_536;
/// Maximum registers accepted in a single inspect, probe, or write request.
pub const MAX_REGS_PER_OP: usize = 64;
/// Maximum entries kept in a session's bounded revision-transition history ring.
pub const MAX_REVISION_HISTORY: usize = 32;
/// Maximum tracked disjoint raw executable-byte mutation spans per session.
pub const MAX_RAW_CODE_MUTATION_SPANS: usize = 64;
/// Maximum preflight memory spans requested per snapshot batch.
pub const MAX_PREFLIGHT_SPANS_PER_BATCH: usize = 256;
/// Maximum contiguous write runs sent per apply-revision batch.
pub const MAX_WRITE_RUNS_PER_BATCH: usize = 256;
/// Maximum steps accepted by a single interactive step or replay request.
pub const MAX_STEPS: u64 = 1_000_000;
/// Maximum events retained per one-shot or interactive Linux/GDB run.
pub const MAX_EVENTS: usize = 4096;
/// Maximum active probes and watches per session.
pub const MAX_PROBES: usize = 256;
/// Maximum per-operation timeout (milliseconds) for Linux sessions.
pub const MAX_TIMEOUT_MS: u64 = 10_000;
/// Maximum number of target argv elements accepted by Linux launches.
pub const MAX_ARGUMENTS: usize = 64;
/// Maximum byte length of each target argv element accepted by Linux launches.
pub const MAX_ARGUMENT_BYTES: usize = 4096;

const GBA_ROM_BASE: u64 = 0x0800_0000;

static NEXT_SESSION_ID: AtomicU64 = AtomicU64::new(1);
static NEXT_SESSION_OWNER: AtomicU64 = AtomicU64::new(1);

pub(crate) fn next_default_session_id() -> Result<u64> {
    NEXT_SESSION_ID
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|_| SdkError::analysis("live session ID counter exhausted"))
}

pub(crate) fn next_session_owner() -> Result<u64> {
    NEXT_SESSION_OWNER
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|_| SdkError::analysis("live session owner counter exhausted"))
}

/// Opaque, session-owned handle to an ephemeral in-session reversible checkpoint.
///
/// Distinct from GBA save RAM files and emulator save-state files. Carries a
/// private per-session owner identity so handles cannot be constructed from raw
/// integers or passed across sessions.
#[derive(Debug, Eq, PartialEq)]
pub struct Checkpoint {
    owner: u64,
    id: CheckpointId,
    token: u64,
}

/// Disjoint raw executable-byte mutation span tracked by a live session.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawCodeMutationSpan {
    /// Static virtual start address of the mutated executable slice.
    pub start: u64,
    /// Length in bytes of the mutated executable slice.
    pub len: u64,
}

mod sealed {
    pub trait LiveBackend {}
}

/// Sealed marker trait naming a live execution backend.
pub trait LiveBackend: sealed::LiveBackend + Copy + Eq + fmt::Debug + 'static {
    /// Short lowercase identifier matching CLI payloads.
    const NAME: &'static str;
}

/// Local Linux x86-64 `ptrace` backend (`ir-linux-adapter`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Linux;

/// Remote GDB Remote Serial Protocol backend (`ir-gdb-adapter`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Gdb;

/// Headless mGBA Game Boy Advance emulator backend (`ir-mgba-adapter`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mgba;

impl sealed::LiveBackend for Linux {}
impl sealed::LiveBackend for Gdb {}
impl sealed::LiveBackend for Mgba {}

impl LiveBackend for Linux {
    const NAME: &'static str = "linux";
}

impl LiveBackend for Gdb {
    const NAME: &'static str = "gdb";
}

impl LiveBackend for Mgba {
    const NAME: &'static str = "gba";
}

/// Kind of active probe tracked inside a [`Session`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SessionProbeKind {
    /// Execution probe at a module coordinate.
    Exec(Coord),
    /// Transfer probe at a module coordinate.
    Transfer(Coord),
    /// Memory watchpoint.
    Watch,
}

/// One journaled event emitted during a session stop or inspection drain.
#[derive(Clone, Debug)]
pub struct SessionEvent {
    /// Branch on which the event occurred.
    pub branch: BranchId,
    /// Monotonic sequence number within the session journal.
    pub sequence: Sequence,
    /// Adapter execution epoch at emission.
    pub epoch: Epoch,
    /// Identifier of the probe that produced this event.
    pub probe_id: ProbeId,
    /// Decoded `IRPB v8` event payload.
    pub payload: EventPayload,
}

/// Outcome returned by [`Session::run`], [`Session::step`], [`Session::step_n`],
/// and [`Session::continue_to_pc`].
#[derive(Clone, Debug)]
pub struct StopOutcome {
    /// Raw `IRPB v8` stop report.
    pub stop: StopReport,
    /// Location where execution stopped.
    pub location: TargetAddr,
    /// Stop reason reported by the adapter.
    pub reason: StopReason,
    /// Adapter epoch at the stop.
    pub epoch: Epoch,
    /// Backend work units executed before stopping.
    pub steps: u64,
    /// Whether the adapter truncated events before returning.
    pub events_truncated: bool,
    /// Whether the target terminated (`Exited` or `Fault`).
    pub terminated: bool,
    /// Conservative merged evidence level after this stop.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation after this stop.
    pub code_generation: CodeGeneration,
    /// Events drained and appended to the journal for this operation.
    pub events: Vec<SessionEvent>,
    /// Current journal branch after recording the stop.
    pub branch: BranchId,
    /// Current journal sequence after recording the stop.
    pub sequence: Sequence,
}

/// Outcome returned by [`Session::inspect`].
#[derive(Clone, Debug)]
pub struct SnapshotOutcome {
    /// Identifier assigned to the captured snapshot in the session journal.
    pub snapshot_id: SnapshotId,
    /// Query-bound partial register and memory capture.
    pub snapshot: PartialState,
    /// Current journal branch after capturing the snapshot.
    pub branch: BranchId,
    /// Current journal sequence after capturing the snapshot.
    pub sequence: Sequence,
    /// Conservative merged evidence level.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation.
    pub code_generation: CodeGeneration,
    /// Events drained immediately prior to taking the snapshot.
    pub events: Vec<SessionEvent>,
    /// Loaded object table when `include_objects` was requested.
    pub objects: Vec<LoadedObject>,
}

/// Outcome returned by [`Session::close`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CloseOutcome {
    /// Whether the adapter child process was confirmed reaped.
    pub reaped: bool,
    /// Whether detach and cleanup completed cleanly with zero exit status.
    pub detach_ok: bool,
    /// Optional diagnostic describing abnormal cleanup or detach failure.
    pub cleanup_error: Option<String>,
}

/// Classification of whether a live memory write overlapped executable code.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutationScopeKind {
    /// Write did not overlap any known executable code span.
    DataOnly,
    /// Write overlapped executable code or advanced the adapter code generation.
    Code,
}

/// Outcome returned by [`Session::write_memory`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WriteMemoryOutcome {
    /// Current journal branch after recording the write.
    pub branch: BranchId,
    /// Current journal sequence after recording the write.
    pub sequence: Sequence,
    /// Whether the write touched executable code.
    pub mutation_scope: MutationScopeKind,
    /// Conservative merged evidence level.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation.
    pub code_generation: CodeGeneration,
}

/// Outcome returned by [`Session::write_regs`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WriteRegsOutcome {
    /// Number of register assignments applied.
    pub count: usize,
    /// Current journal branch after recording the write.
    pub branch: BranchId,
    /// Current journal sequence after recording the write.
    pub sequence: Sequence,
    /// Conservative merged evidence level.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation.
    pub code_generation: CodeGeneration,
}

/// Outcome returned by [`Session::interrupt`].
#[derive(Clone, Debug)]
pub struct InterruptOutcome {
    /// Stop report returned by the adapter after interrupting execution.
    pub stop: StopReport,
    /// Conservative merged evidence level.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation.
    pub code_generation: CodeGeneration,
    /// Current journal branch after recording attestation.
    pub branch: BranchId,
    /// Current journal sequence after recording attestation.
    pub sequence: Sequence,
}

/// Classification of a single contiguous byte difference reported by `diff_live`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiveDiffKind {
    /// Live bytes match the active managed patch revision.
    MatchesActivePatch,
    /// Active patch bytes appear reverted back to base bytes.
    RevertedActivePatch,
    /// Live bytes match neither the base image nor the active patch revision.
    Unknown,
}

impl LiveDiffKind {
    /// Stable lowercase identifier used in CLI JSON payloads.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MatchesActivePatch => "matches_active_patch",
            Self::RevertedActivePatch => "reverted_active_patch",
            Self::Unknown => "unknown",
        }
    }
}

/// One contiguous byte mismatch found during a read-only `diff_live` scan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiveDiffEntry {
    /// Static virtual address where the run begins.
    pub static_addr: u64,
    /// Runtime virtual address where the run begins.
    pub runtime_addr: u64,
    /// Expected unmodified base bytes for the run.
    pub base_bytes: Vec<u8>,
    /// Live bytes observed from the target.
    pub live_bytes: Vec<u8>,
    /// Relationship between live bytes, base bytes, and active patch revision.
    pub kind: LiveDiffKind,
}

/// Read-only executable byte comparison produced by `diff_live`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiveDiffReport {
    /// Active managed revision identifier at scan completion.
    pub revision_id: RevisionId,
    /// Conservative evidence level after recording any detected drift.
    pub evidence_level: EvidenceLevel,
    /// Monotonic code generation.
    pub code_generation: CodeGeneration,
    /// Total executable bytes successfully read and compared.
    pub scanned_bytes: usize,
    /// Number of candidate spans skipped (unmapped, unreadable, or relocated).
    pub skipped_spans: usize,
    /// Tracked patch/raw-mutation bytes omitted due to `max_bytes` budget.
    pub omitted_tracked_bytes: usize,
    /// Disjoint byte differences detected during the scan.
    pub diffs: Vec<LiveDiffEntry>,
}

/// Status tag recorded in [`RevisionRecord`] inside the bounded history ring.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RevisionRecordStatus {
    /// Target already matched the requested revision and no bytes were written.
    NoOp,
    /// Session metadata updated without remote byte writes.
    MetadataTransition,
    /// Remote bytes failed preflight verification before any patch write ran.
    PreflightMismatch,
    /// All planned write ranges were acknowledged.
    Applied,
    /// Some write ranges succeeded before a later batch failed.
    Partial,
    /// Write failed before confirming whether any byte changed.
    Failed,
}

impl RevisionRecordStatus {
    /// Stable lowercase identifier used in CLI JSON payloads.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoOp => "no_op",
            Self::MetadataTransition => "metadata_transition",
            Self::PreflightMismatch => "preflight_mismatch",
            Self::Applied => "applied",
            Self::Partial => "partial",
            Self::Failed => "failed",
        }
    }
}

/// One bounded audit entry in a session's revision-transition history.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RevisionRecord {
    /// Requested revision identifier.
    pub requested_revision_id: RevisionId,
    /// Active revision identifier before the attempt.
    pub previous_revision_id: RevisionId,
    /// Whether the transition reconciled against observed live bytes.
    pub from_observed: bool,
    /// Honest outcome classification.
    pub status: RevisionRecordStatus,
    /// Bytes written when acknowledged.
    pub changed_bytes: Option<usize>,
    /// Contiguous write runs acknowledged.
    pub runs: Option<usize>,
    /// Confirmed write runs before a partial failure.
    pub applied_runs: Option<usize>,
    /// Address and byte offset of a preflight mismatch, when applicable.
    pub mismatch_location: Option<(u64, usize)>,
    /// Diagnostic error string on partial or failed writes.
    pub error: Option<String>,
}

/// Honest outcome of an attempted live revision transition on `Session<T, Gdb>`.
///
/// Failed variants never imply that remote bytes were rolled back. Callers must
/// explicitly inspect or restore target memory before resuming execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MutationOutcome {
    /// Target already matched the requested revision and no bytes were written.
    NoOp {
        /// Active revision identifier after the check.
        revision_id: RevisionId,
        /// Active revision identifier before the check.
        previous_revision_id: RevisionId,
        /// Whether live bytes were reconciled with `from_observed`.
        from_observed: bool,
        /// Conservative evidence level after the check.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation after the check.
        code_generation: CodeGeneration,
    },
    /// Session revision metadata changed without writing remote bytes.
    MetadataOnly {
        /// Active revision identifier after the transition.
        revision_id: RevisionId,
        /// Active revision identifier before the transition.
        previous_revision_id: RevisionId,
        /// Whether live bytes were reconciled with `from_observed`.
        from_observed: bool,
        /// Conservative evidence level after the transition.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation after the transition.
        code_generation: CodeGeneration,
    },
    /// Every planned write range was acknowledged by the target adapter.
    Applied {
        /// Active revision identifier after the transition.
        revision_id: RevisionId,
        /// Active revision identifier before the transition.
        previous_revision_id: RevisionId,
        /// Whether live bytes were reconciled with `from_observed`.
        from_observed: bool,
        /// Total remote bytes written across all runs.
        changed_bytes: usize,
        /// Number of contiguous write runs acknowledged.
        runs: usize,
        /// Journal branch created for this mutation.
        branch: BranchId,
        /// Journal sequence assigned to this mutation.
        sequence: Sequence,
        /// Conservative evidence level after the transition.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation after the transition.
        code_generation: CodeGeneration,
    },
    /// Remote bytes failed preflight verification before any patch write ran.
    ///
    /// No patch bytes were written, and session evidence is permanently marked
    /// [`EvidenceLevel::Diverged`].
    PreflightMismatch {
        /// Revision identifier that was requested.
        requested_revision_id: RevisionId,
        /// Revision identifier that remained active.
        previous_revision_id: RevisionId,
        /// Static address where the first mismatch occurred.
        static_addr: u64,
        /// Byte offset within the checked span.
        offset: usize,
        /// Translated runtime address where the mismatch occurred.
        runtime_addr: u64,
        /// Expected byte value.
        expected: u8,
        /// Observed remote byte value.
        remote: u8,
        /// Conservative evidence level after recording divergence.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation.
        code_generation: CodeGeneration,
    },
    /// Some write ranges succeeded before a later batch failed.
    ///
    /// Remote memory was NOT rolled back; inspect or restore explicitly.
    Partial {
        /// Revision identifier that was requested.
        requested_revision_id: RevisionId,
        /// Revision identifier recorded as previously active.
        previous_revision_id: RevisionId,
        /// Whether live bytes were reconciled with `from_observed`.
        from_observed: bool,
        /// Number of write runs confirmed before failure.
        applied_runs: usize,
        /// Underlying failure message.
        error: String,
        /// Conservative evidence level after recording partial mutation.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation after advancing past confirmed writes.
        code_generation: CodeGeneration,
    },
    /// A write attempt failed before confirming whether any byte in the failed
    /// batch changed on the target. Remote state is uncertain and NOT rolled back.
    Uncertain {
        /// Revision identifier that was requested.
        requested_revision_id: RevisionId,
        /// Revision identifier recorded as previously active.
        previous_revision_id: RevisionId,
        /// Whether live bytes were reconciled with `from_observed`.
        from_observed: bool,
        /// Underlying failure message.
        error: String,
        /// Conservative evidence level.
        evidence_level: EvidenceLevel,
        /// Monotonic code generation.
        code_generation: CodeGeneration,
    },
}

/// Owned, type-safe live runtime session bound to target `T` and backend `B`.
///
/// All transport, journal, and image-binding fields are private. Dropping a
/// session shuts down, kills if necessary, and reaps the underlying adapter.
pub struct Session<T: Target, B: LiveBackend> {
    #[cfg(unix)]
    process: Option<AdapterProcess>,
    #[cfg(not(unix))]
    _no_unix: (),
    owner_id: u64,
    op_timeout: Duration,
    terminal_reason: Option<String>,
    base_image: AdmittedImage,
    image: AdmittedImage,
    evidence_image: Option<AdmittedImage>,
    active_revision: RevisionId,
    active_patches: PatchSet,
    checkpoint_revisions: BTreeMap<u64, (RevisionId, PatchSet)>,
    next_checkpoint_token: u64,
    live_checkpoints: BTreeMap<u64, u64>,
    journal: EventJournal,
    pub(super) mappings: super::MappingJournal,
    pub(super) last_observation_epoch: Epoch,
    retained: usize,
    probes: BTreeMap<u64, SessionProbeKind>,
    active_thread: Option<String>,
    thread_epoch: u64,
    snapshot_threads: BTreeMap<u64, (Option<String>, u64)>,
    diverged_or_mutated_code: bool,
    cleanup_result: Option<CloseOutcome>,
    revision_history: VecDeque<RevisionRecord>,
    raw_code_mutations: Vec<RawCodeMutationSpan>,
    raw_code_mutations_overflow: bool,
    #[cfg(feature = "live")]
    mgba_scope: Option<MgbaReplayScope>,
    _target: PhantomData<T>,
    _backend: PhantomData<B>,
}

/// Contiguous byte run used by live patch preflight verification and write planning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatchTransitionRun {
    /// Static virtual address where this contiguous run begins.
    pub static_addr: u64,
    /// Expected current bytes prior to applying the transition.
    pub expected_current: Vec<u8>,
    /// Target replacement bytes after applying the transition.
    pub target_bytes: Vec<u8>,
}

/// Build an owned copy of an unmodified [`Program<T>`]'s admitted image.
pub(crate) fn admit_program_copy<T: Target>(
    program: &Program<T>,
    placement_base: Option<u64>,
) -> Result<AdmittedImage> {
    let image = program.image();
    let placement = |is_pie: bool| {
        if let Some(base) = placement_base {
            PlacementRequest::at(base)
        } else if is_pie {
            PlacementRequest::at(image.load_base())
        } else {
            PlacementRequest::default()
        }
    };
    let admitted = match image.bytes() {
        ImageBytes::Elf(elf) => ir_image::admit(
            ImageSource::Elf(program.source_bytes()),
            placement(elf.pie),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::Pe(_) => ir_image::admit(
            ImageSource::Pe(program.source_bytes()),
            placement(true),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::N64(_) => ir_image::admit(
            ImageSource::N64(program.source_bytes().to_vec()),
            PlacementRequest::default(),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::Gba { rom, symbols } => ir_image::admit_cartridge(
            rom.clone(),
            symbols.clone(),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )?,
    };
    Ok(admitted)
}

/// Build an owned admitted image copy matching a patched [`Revision<T>`].
pub(crate) fn admit_revision_copy<T: Target>(
    rev: &Revision<T>,
    placement_base: Option<u64>,
) -> Result<(AdmittedImage, AdmittedImage)> {
    let base_copy = admit_program_copy(&rev.base(), placement_base)?;
    let patched_base = admit_program_copy(&rev.base(), placement_base)?;
    let patched = patched_base
        .with_patch_set(rev.patches().clone())?
        .into_admitted();
    Ok((base_copy, patched))
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_session<T: Target, B: LiveBackend>(
    session_id: u64,
    mut process: AdapterProcess,
    op_timeout: Duration,
    base_image: AdmittedImage,
    image: AdmittedImage,
    evidence_image: Option<AdmittedImage>,
    active_revision: RevisionId,
    active_patches: PatchSet,
    mgba_scope: Option<MgbaReplayScope>,
) -> Result<Session<T, B>> {
    let contract = process.machine().contract().clone();
    let attestation = process.machine().attestation();
    let inventory = process.machine().loaded_objects();
    let retained = inventory_bytes(inventory);
    if retained > MAX_HISTORY_BYTES {
        return Err(SdkError::analysis(
            "initial object inventory exceeds journal retention limit",
        ));
    }
    let sid = SessionId::new(session_id).map_err(|e| SdkError::analysis(e.to_string()))?;
    let mut journal = EventJournal::new_with_attestation(
        sid,
        contract,
        inventory.to_vec(),
        attestation.clone(),
    )
    .map_err(|e| SdkError::analysis(e.to_string()))?;
    if !active_revision.is_base() {
        journal
            .set_initial_revision(Some(*active_revision.as_bytes()))
            .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    let initial_thread = if B::NAME == Gdb::NAME {
        match process.machine().list_threads() {
            Ok(list) => list.into_iter().find(|t| t.current).map(|t| t.id),
            Err(e) if is_fatal_transport_error(&e) => {
                return Err(SdkError::analysis(format!(
                    "session startup thread query failed: {e}"
                )));
            }
            Err(_) => None,
        }
    } else {
        None
    };
    let diverged_or_mutated =
        attestation.evidence_level == EvidenceLevel::Diverged || attestation.code_generation.0 > 0;
    let owner_id = next_session_owner()?;
    Ok(Session {
        process: Some(process),
        owner_id,
        op_timeout,
        terminal_reason: None,
        base_image,
        image,
        evidence_image,
        active_revision,
        active_patches,
        checkpoint_revisions: BTreeMap::new(),
        next_checkpoint_token: 1,
        live_checkpoints: BTreeMap::new(),
        mappings: super::MappingJournal::new(T::MACHINE, journal.cursor()),
        journal,
        last_observation_epoch: Epoch(0),
        retained,
        probes: BTreeMap::new(),
        active_thread: initial_thread,
        thread_epoch: 0,
        snapshot_threads: BTreeMap::new(),
        diverged_or_mutated_code: diverged_or_mutated,
        cleanup_result: None,
        revision_history: VecDeque::new(),
        raw_code_mutations: Vec::new(),
        raw_code_mutations_overflow: false,
        mgba_scope,
        _target: PhantomData,
        _backend: PhantomData,
    })
}

/// Distinguish fatal transport/protocol errors (must reap adapter) from
/// recoverable remote errors that leave the framed session usable.
pub fn is_fatal_transport_error(err: &RuntimeError) -> bool {
    matches!(
        err,
        RuntimeError::Io(_)
            | RuntimeError::Protocol(_)
            | RuntimeError::RemoteIo
            | RuntimeError::EventQueueFull
            | RuntimeError::DrainPageLimit
    )
}

pub use arch_common::hex_bytes;

/// Decode a non-empty hexadecimal byte string up to [`MAX_MEM_READ_BYTES`] bytes.
pub fn decode_hex(text: &str) -> Result<Vec<u8>> {
    let raw = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    if raw.is_empty() {
        return Err(SdkError::invalid_argument("hex payload must be non-empty"));
    }
    if !raw.len().is_multiple_of(2) {
        return Err(SdkError::invalid_argument(
            "hex payload must have an even number of digits",
        ));
    }
    if raw.len() / 2 > MAX_MEM_READ_BYTES as usize {
        return Err(SdkError::invalid_argument(format!(
            "write length exceeds maximum ({MAX_MEM_READ_BYTES} bytes)"
        )));
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = (pair[0] as char).to_digit(16).ok_or_else(|| {
            SdkError::invalid_argument(format!("invalid hex digit {:?}", pair[0] as char))
        })? as u8;
        let lo = (pair[1] as char).to_digit(16).ok_or_else(|| {
            SdkError::invalid_argument(format!("invalid hex digit {:?}", pair[1] as char))
        })? as u8;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

/// Default execution context ID for `arch` (`1` Thumb for GBA, `0` otherwise).
pub fn default_context(arch: MachineTarget) -> u32 {
    u32::from(arch.profile().isa() == arch_common::Isa::Gba)
}

/// Validate and parse a register name or numeric alias (`r0`/`reg0`) for `arch`.
pub fn parse_reg_name(arch: MachineTarget, name: &str) -> Result<RegId> {
    if let Some(num) = name.strip_prefix("reg").or_else(|| name.strip_prefix('r'))
        && let Ok(id) = num.parse::<u16>()
        && !(arch.profile().isa() == arch_common::Isa::X86_64
            && matches!(name, "r8" | "r9" | "r10" | "r11" | "r12" | "r13" | "r14" | "r15"))
    {
        let reg = RegId(id);
        if arch.bank().width(reg).is_some() {
            return Ok(reg);
        }
        return Err(SdkError::invalid_argument(format!(
            "register ID {id} is not valid for {}",
            arch.profile().isa()
        )));
    }
    if arch.profile().isa() == arch_common::Isa::X86_64 && name == "rflags" {
        return Ok(arch_common::registers::x86::RFLAGS);
    }
    if arch.profile().isa() == arch_common::Isa::Gba && name.eq_ignore_ascii_case("cpsr") {
        return Err(SdkError::invalid_argument(
            "GBA does not expose a packed 'cpsr' register; use the individual flag registers: n, z, c, v, t",
        ));
    }
    arch.bank()
        .physical()
        .map(|(r, _)| r)
        .find(|&r| arch.bank().name(r) == Some(name))
        .ok_or_else(|| {
            SdkError::invalid_argument(format!("unknown {} register {name:?}", arch.profile().isa()))
        })
}

/// Parse a map of register names to decimal/hex values into a validated [`StateDelta`].
pub fn parse_write_regs(
    arch: MachineTarget,
    registers: &BTreeMap<String, String>,
) -> Result<StateDelta> {
    let mut delta = StateDelta::default();
    for (name, val_s) in registers {
        let reg = parse_reg_name(arch, name)?;
        let width = arch.bank().width(reg).ok_or_else(|| {
            SdkError::invalid_argument(format!("unknown register width for {name:?}"))
        })?;
        let bits = if width.bits() > 64 {
            Bits::parse(width, val_s).map_err(|e| {
                SdkError::invalid_argument(format!(
                    "invalid {}-bit value {val_s:?} for register {name:?}: {e}",
                    width.bits()
                ))
            })?
        } else {
            let (radix, digits) = if let Some(h) = val_s
                .strip_prefix("0x")
                .or_else(|| val_s.strip_prefix("0X"))
            {
                (16, h)
            } else {
                (10, val_s.as_str())
            };
            let val = u64::from_str_radix(digits, radix).map_err(|e| {
                SdkError::invalid_argument(format!("invalid register value {val_s:?}: {e}"))
            })?;
            if width.bits() < 64 && (val >> width.bits()) != 0 {
                return Err(SdkError::invalid_argument(format!(
                    "value {val_s:?} exceeds {}-bit width of register {name:?}",
                    width.bits()
                )));
            }
            Bits::from_u64(width, val)
        };
        if delta.regs.insert(reg, bits).is_some() {
            return Err(SdkError::invalid_argument(format!(
                "duplicate or conflicting register assignment for {name:?} (RegId({}))",
                reg.0
            )));
        }
    }
    Ok(delta)
}

/// Build a static-address-to-replacement-byte map for `patches`.
pub fn active_patch_byte_map(patches: &PatchSet) -> BTreeMap<u64, u8> {
    let mut map = BTreeMap::new();
    for edit in patches.edits() {
        for (i, &b) in edit.replacement().iter().enumerate() {
            map.insert(edit.addr() + i as u64, b);
        }
    }
    map
}

/// Return executable byte slices from `image`, excluding the Game Pak GPIO/RTC
/// MMIO window on GBA cartridges.
pub fn base_exec_slices(image: &AdmittedImage) -> Vec<(u64, &[u8])> {
    let mut out = Vec::new();
    match image.bytes() {
        ImageBytes::Elf(elf) => {
            for (start, bytes) in elf.executable_bytes() {
                out.push((start, bytes));
            }
        }
        ImageBytes::Pe(pe) => {
            for (start, bytes) in pe.executable_bytes() {
                out.push((start, bytes));
            }
        }
        ImageBytes::Gba { rom, .. } => {
            // Exclude the Game Pak GPIO/RTC MMIO window (0x0800_00c0..0x0800_0100)
            // so diff_live and recovery never compare or write ROM bytes to GPIO.
            let header_cap = (gba_image::HEADER_END - gba_image::ROM) as usize;
            let foldable_off = (gba_image::FOLDABLE_START - gba_image::ROM) as usize;
            out.push((GBA_ROM_BASE, &rom[..rom.len().min(header_cap)]));
            if rom.len() > foldable_off {
                out.push((gba_image::FOLDABLE_START, &rom[foldable_off..]));
            }
        }
        ImageBytes::N64(n64) => {
            let range = n64.kernel_range();
            let start = ir_image::n64::BOOT_START;
            let len = (range.end.saturating_sub(range.start) as usize)
                .min(n64.normalized.len().saturating_sub(start));
            out.push((n64.entry.pc, &n64.normalized[start..start + len]));
        }
    }
    out
}

/// Compute expected runtime executable bytes (`None` for loader-owned or
/// relocated slots without a deterministic static byte baseline).
pub fn runtime_exec_expected_bytes(
    image: &AdmittedImage,
    static_start: u64,
    slice: &[u8],
    placement: &Placement,
) -> Vec<Option<u8>> {
    let mut out: Vec<Option<u8>> = slice.iter().map(|&b| Some(b)).collect();
    let len = slice.len() as u64;
    let end = static_start.saturating_add(len);
    match image.bytes() {
        ImageBytes::Pe(pe) => {
            if pe.overlaps_import_slot(static_start, slice.len()) {
                for (i, slot) in out.iter_mut().enumerate() {
                    if pe.overlaps_import_slot(static_start + i as u64, 1) {
                        *slot = None;
                    }
                }
            }
            let delta = placement.runtime_base.wrapping_sub(pe.base());
            for (slot_va, orig_word, backed_avail) in pe.dir64_va_relocs_in(static_start, len) {
                let Some(slot_end) = slot_va.checked_add(8) else {
                    continue;
                };
                let ov_start = slot_va.max(static_start);
                let ov_end = slot_end.min(end);
                if backed_avail < 8 {
                    for va in ov_start..ov_end {
                        out[(va - static_start) as usize] = None;
                    }
                    continue;
                }
                if delta != 0 {
                    let rebased = orig_word.wrapping_add(delta).to_le_bytes();
                    for va in ov_start..ov_end {
                        out[(va - static_start) as usize] = Some(rebased[(va - slot_va) as usize]);
                    }
                }
            }
        }
        ImageBytes::Elf(elf) => {
            for &(lo, hi) in elf.relocation_spans() {
                if lo >= end || hi <= static_start {
                    continue;
                }
                let ov_start = lo.max(static_start);
                let ov_end = hi.min(end);
                for va in ov_start..ov_end {
                    out[(va - static_start) as usize] = None;
                }
            }
            if elf.overlaps_unverified_bytes(static_start, slice.len()) {
                for (i, slot) in out.iter_mut().enumerate() {
                    if slot.is_some() && elf.overlaps_unverified_bytes(static_start + i as u64, 1) {
                        *slot = None;
                    }
                }
            }
        }
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => {}
    }
    out
}

/// Compute contiguous preflight verification runs and write runs transitioning
/// from `current` (plus tracked `raw_mutations`) to `target`.
pub fn compute_patch_transition_runs_with_raw(
    current: &PatchSet,
    target: &PatchSet,
    raw_mutations: &[RawCodeMutationSpan],
    base_image: &AdmittedImage,
    placement: &Placement,
) -> Result<(Vec<PatchTransitionRun>, Vec<PatchTransitionRun>)> {
    let mut map: BTreeMap<u64, (u8, Option<u8>, Option<u8>)> = BTreeMap::new();
    if !raw_mutations.is_empty() {
        let exec = base_exec_slices(base_image);
        for &RawCodeMutationSpan {
            start: mut_start,
            len: mut_len,
        } in raw_mutations
        {
            let mut_end = mut_start.saturating_add(mut_len);
            for &(seg_start, seg_bytes) in &exec {
                let seg_end = seg_start.saturating_add(seg_bytes.len() as u64);
                let ov_start = mut_start.max(seg_start);
                let ov_end = mut_end.min(seg_end);
                if ov_end <= ov_start {
                    continue;
                }
                let sub_off = (ov_start - seg_start) as usize;
                let sub_len = (ov_end - ov_start) as usize;
                let rt_expected = runtime_exec_expected_bytes(
                    base_image,
                    ov_start,
                    &seg_bytes[sub_off..sub_off + sub_len],
                    placement,
                );
                for (i, b_opt) in rt_expected.into_iter().enumerate() {
                    let addr = ov_start + i as u64;
                    let Some(b) = b_opt else {
                        return Err(SdkError::analysis(format!(
                            "cannot reconcile raw write over loader-owned/relocated byte at {addr:#x} without a live baseline"
                        )));
                    };
                    map.entry(addr).or_insert((b, None, None));
                }
            }
        }
    }
    for edit in current.edits() {
        for (i, (&orig, &repl)) in edit.original().iter().zip(edit.replacement()).enumerate() {
            let addr = edit.addr() + i as u64;
            let entry = map.entry(addr).or_insert((orig, None, None));
            if entry.0 != orig {
                return Err(SdkError::analysis(format!(
                    "inconsistent base byte at {addr:#x} between image and active revision"
                )));
            }
            entry.1 = Some(repl);
        }
    }
    for edit in target.edits() {
        for (i, (&orig, &repl)) in edit.original().iter().zip(edit.replacement()).enumerate() {
            let addr = edit.addr() + i as u64;
            let entry = map.entry(addr).or_insert((orig, None, None));
            if entry.0 != orig {
                return Err(SdkError::analysis(format!(
                    "inconsistent base byte at {addr:#x} between active and target revision"
                )));
            }
            entry.2 = Some(repl);
        }
    }
    let mut preflight_runs: Vec<PatchTransitionRun> = Vec::new();
    let mut write_runs: Vec<PatchTransitionRun> = Vec::new();
    for (addr, (base, cur_opt, next_opt)) in map {
        let cur = cur_opt.unwrap_or(base);
        let next = next_opt.unwrap_or(base);
        if let Some(last) = preflight_runs.last_mut()
            && last.static_addr + last.expected_current.len() as u64 == addr
        {
            last.expected_current.push(cur);
            last.target_bytes.push(next);
        } else {
            preflight_runs.push(PatchTransitionRun {
                static_addr: addr,
                expected_current: vec![cur],
                target_bytes: vec![next],
            });
        }
        if cur != next {
            if let Some(last) = write_runs.last_mut()
                && last.static_addr + last.expected_current.len() as u64 == addr
            {
                last.expected_current.push(cur);
                last.target_bytes.push(next);
            } else {
                write_runs.push(PatchTransitionRun {
                    static_addr: addr,
                    expected_current: vec![cur],
                    target_bytes: vec![next],
                });
            }
        }
    }
    Ok((preflight_runs, write_runs))
}

impl<T: Target, B: LiveBackend> Session<T, B> {
    /// Short name of the attached runtime backend (`"linux"`, `"gdb"`, or `"gba"`).
    pub fn backend_name(&self) -> &'static str {
        B::NAME
    }

    /// Borrow the negotiated IRPB image contract.
    pub fn contract(&self) -> &ImageContract {
        self.journal.contract()
    }

    /// Borrow the current conservative journal attestation report.
    pub fn attestation(&self) -> &AttestationReport {
        self.journal.attestation()
    }

    /// Current conservative evidence level.
    pub fn evidence_level(&self) -> EvidenceLevel {
        self.journal.attestation().evidence_level
    }

    /// Current monotonic code generation.
    pub fn code_generation(&self) -> CodeGeneration {
        self.journal.attestation().code_generation
    }

    /// Active managed revision identifier (`RevisionId::BASE` unless patched).
    pub fn active_revision(&self) -> RevisionId {
        self.active_revision
    }

    /// Active managed patch set (empty on base sessions).
    pub fn active_patches(&self) -> &PatchSet {
        &self.active_patches
    }

    /// Lowercase SHA-1 digest of the bound base image.
    pub fn base_digest(&self) -> &str {
        self.base_image.digest()
    }

    /// Lowercase SHA-1 (or domain-separated revision) digest of the active image.
    pub fn effective_digest(&self) -> &str {
        self.image.digest()
    }

    /// Borrow the active admitted image (base or initially patched).
    pub fn effective_image(&self) -> &AdmittedImage {
        &self.image
    }

    /// Return the adapter's currently known loaded-object table without
    /// mutating the journal or issuing a snapshot RPC.
    pub fn loaded_objects(&mut self) -> Vec<LoadedObject> {
        #[cfg(unix)]
        {
            self.process
                .as_mut()
                .map(|p| p.machine().loaded_objects().to_vec())
                .unwrap_or_default()
        }
        #[cfg(not(unix))]
        {
            Vec::new()
        }
    }

    /// Borrow the session's append-only event journal (crate-internal so
    /// external callers cannot bypass [`Self::observations`] with raw
    /// `ir_workbench::evidence` selection over pre-mutation segments).
    #[allow(dead_code)]
    pub(crate) fn journal(&self) -> &EventJournal {
        &self.journal
    }

    /// Whether the journal's active revision has changed from its initial revision.
    pub fn revision_changed(&self) -> bool {
        self.journal.revision() != self.journal.initial_revision()
    }

    /// Current journal cursor (branch and sequence).
    pub fn cursor(&self) -> ir_runtime::journal::Cursor {
        self.journal.cursor()
    }

    /// Borrow the bounded ring buffer of revision-transition audit records.
    pub fn revision_history(&self) -> &VecDeque<RevisionRecord> {
        &self.revision_history
    }

    /// Whether the underlying adapter process is still live and usable.
    pub fn is_live(&self) -> bool {
        #[cfg(unix)]
        {
            self.process.is_some()
        }
        #[cfg(not(unix))]
        {
            false
        }
    }

    /// Terminal reason recorded when the session exited, faulted, or was poisoned.
    pub fn terminal_reason(&self) -> Option<&str> {
        self.terminal_reason.as_deref()
    }

    /// Whether the session currently diverges from its unmodified base image or
    /// has permanently mutated code generation.
    pub fn is_patched_or_diverged(&mut self) -> bool {
        #[cfg(unix)]
        if let Some(proc) = self.process.as_mut() {
            let att = proc.machine().attestation();
            self.note_attestation(&att);
        }
        let att = self.journal.attestation();
        self.diverged_or_mutated_code
            || !self.active_revision.is_base()
            || self.journal.contract().sha1.to_string() != self.base_image.digest()
            || att.evidence_level == EvidenceLevel::Diverged
            || att.code_generation.0 > 0
    }

    /// Return the currently selected GDB thread identifier, if known.
    pub fn active_thread(&self) -> Option<&str> {
        self.active_thread.as_deref()
    }

    /// Monotonic counter bumped whenever thread selection may have changed.
    pub fn thread_epoch(&self) -> u64 {
        self.thread_epoch
    }

    /// Recorded `(thread_id, thread_epoch)` captured when `snapshot_id` was taken.
    pub fn snapshot_thread(&self, snapshot_id: u64) -> Option<(Option<&str>, u64)> {
        self.snapshot_threads
            .get(&snapshot_id)
            .map(|(t, e)| (t.as_deref(), *e))
    }

    /// Active probe kind registered under `probe_id`, if any.
    pub fn probe_kind(&self, probe_id: u64) -> Option<SessionProbeKind> {
        self.probes.get(&probe_id).copied()
    }

    /// Number of currently registered active probes and watches.
    pub fn probe_count(&self) -> usize {
        self.probes.len()
    }

    /// Locate an already-installed execution probe at `coord`.
    pub fn find_exec_probe(&self, coord: Coord) -> Option<ProbeId> {
        self.probes
            .iter()
            .find(|(_, kind)| matches!(kind, SessionProbeKind::Exec(c) if *c == coord))
            .map(|(&id, _)| ProbeId(id))
    }

    /// Locate an already-installed transfer probe at `coord`.
    pub fn find_transfer_probe(&self, coord: Coord) -> Option<ProbeId> {
        self.probes
            .iter()
            .find(|(_, kind)| matches!(kind, SessionProbeKind::Transfer(c) if *c == coord))
            .map(|(&id, _)| ProbeId(id))
    }

    /// Return the replay scope recorded when launching an mGBA session, if any.
    #[cfg(feature = "live")]
    pub fn mgba_scope(&self) -> Option<&MgbaReplayScope> {
        self.mgba_scope.as_ref()
    }

    pub(crate) fn note_attestation(&mut self, att: &AttestationReport) {
        if att.evidence_level == EvidenceLevel::Diverged || att.code_generation.0 > 0 {
            self.diverged_or_mutated_code = true;
        }
    }

    pub(crate) fn record_revision_event(&mut self, entry: RevisionRecord) {
        if self.revision_history.len() >= MAX_REVISION_HISTORY {
            self.revision_history.pop_front();
        }
        self.revision_history.push_back(entry);
    }

    fn record_raw_code_mutation(&mut self, rt_start: u64, len: usize) -> bool {
        if len == 0 {
            return false;
        }
        let Some(rt_end) = rt_start.checked_add(len as u64) else {
            self.raw_code_mutations_overflow = true;
            return true;
        };
        let placement = self.journal.contract().placement.clone();
        let base_load_base = self.base_image.load_base();
        let is_cart_or_boot = matches!(
            self.base_image.bytes(),
            ImageBytes::Gba { .. } | ImageBytes::N64(_)
        );
        let to_runtime_static = |static_addr: u64| -> Option<u64> {
            let gdb_static = if is_cart_or_boot {
                static_addr
            } else {
                static_addr
                    .checked_sub(base_load_base)?
                    .checked_add(placement.static_base)?
            };
            placement.static_to_runtime(gdb_static)
        };
        let mut overlapped_exec = false;
        for (seg_start, seg_bytes) in base_exec_slices(&self.base_image) {
            let Some(seg_rt_start) = to_runtime_static(seg_start) else {
                continue;
            };
            let seg_rt_end = seg_rt_start.saturating_add(seg_bytes.len() as u64);
            let ov_rt_start = rt_start.max(seg_rt_start);
            let ov_rt_end = rt_end.min(seg_rt_end);
            if ov_rt_end <= ov_rt_start {
                continue;
            }
            let ov_start = seg_start + (ov_rt_start - seg_rt_start);
            let ov_end = seg_start + (ov_rt_end - seg_rt_start);
            overlapped_exec = true;
            let mut merged = (ov_start, ov_end);
            let mut retained = Vec::with_capacity(self.raw_code_mutations.len() + 1);
            for &span in &self.raw_code_mutations {
                let e = span.start.saturating_add(span.len);
                if e >= merged.0 && span.start <= merged.1 {
                    merged = (merged.0.min(span.start), merged.1.max(e));
                } else {
                    retained.push(span);
                }
            }
            retained.push(RawCodeMutationSpan {
                start: merged.0,
                len: merged.1 - merged.0,
            });
            retained.sort_unstable_by_key(|span| (span.start, span.len));
            if retained.len() > MAX_RAW_CODE_MUTATION_SPANS {
                self.raw_code_mutations_overflow = true;
                retained.truncate(MAX_RAW_CODE_MUTATION_SPANS);
            }
            self.raw_code_mutations = retained;
        }
        overlapped_exec
    }

    pub(crate) fn to_runtime_addr(&self, static_addr: u64) -> Result<u64> {
        let placement = &self.journal.contract().placement;
        let base_load_base = self.base_image.load_base();
        let is_cart_or_boot = matches!(
            self.base_image.bytes(),
            ImageBytes::Gba { .. } | ImageBytes::N64(_)
        );
        let gdb_static = if is_cart_or_boot {
            static_addr
        } else {
            static_addr
                .checked_sub(base_load_base)
                .and_then(|rva| rva.checked_add(placement.static_base))
                .ok_or_else(|| {
                    SdkError::analysis(format!(
                        "address {static_addr:#x} outside session static base {base_load_base:#x}"
                    ))
                })?
        };
        placement.static_to_runtime(gdb_static).ok_or_else(|| {
            SdkError::analysis(format!(
                "address {static_addr:#x} lies outside session placement"
            ))
        })
    }

    #[cfg(unix)]
    pub(crate) fn process_mut(&mut self) -> Result<&mut AdapterProcess> {
        let Some(proc) = self.process.as_mut() else {
            let reason = self.terminal_reason.as_deref().unwrap_or("exited or poisoned");
            return Err(SdkError::analysis(format!(
                "runtime session is no longer live ({reason}); extract any eligible observations before closing the session"
            )));
        };
        proc.set_deadline(Instant::now() + self.op_timeout);
        Ok(proc)
    }

    #[cfg(not(unix))]
    pub(crate) fn process_mut(&mut self) -> Result<&mut ()> {
        Err(SdkError::analysis("live runtime sessions require Unix"))
    }

    pub(crate) fn terminate(&mut self, reason: String) {
        self.terminal_reason = Some(reason);
        #[cfg(unix)]
        if let Some(mut proc) = self.process.take() {
            let att = proc.machine().attestation();
            self.note_attestation(&att);
            let _ = self.journal.record_attestation(&att);
            let reap = proc.close_and_reap_report();
            let err = if reap.reaped && reap.clean_exit {
                None
            } else {
                reap.stderr_tail
                    .or_else(|| Some("adapter exited abnormally during close/detach".into()))
            };
            self.cleanup_result = Some(CloseOutcome {
                reaped: reap.reaped,
                detach_ok: reap.clean_exit && reap.reaped,
                cleanup_error: err,
            });
        }
        self.probes.clear();
    }

    pub(crate) fn poison(&mut self, reason: String) {
        self.journal.close_gap(Gap::Transport, None);
        self.terminate(reason);
    }

    pub(crate) fn retain(&mut self, bytes: usize, stop: Option<StopReport>) -> Result<()> {
        if bytes > MAX_HISTORY_BYTES - self.retained {
            let diverged = make_diverged_attestation(
                self.journal.attestation(),
                self.journal.attestation().code_generation,
                "journal retention limit exceeded".into(),
            );
            let _ = self.journal.record_attestation(&diverged);
            self.diverged_or_mutated_code = true;
            self.journal.close_gap(Gap::RetentionLimit, stop);
            self.terminate("journal retention limit".into());
            return Err(SdkError::analysis(
                "runtime session terminated at the 64 MiB journal limit; the last operation may have taken effect without a complete record",
            ));
        }
        self.retained += bytes;
        Ok(())
    }

    pub(crate) fn publish<R>(
        &mut self,
        transition: impl FnOnce(&mut EventJournal) -> std::result::Result<R, RuntimeError>,
    ) -> Result<R> {
        transition(&mut self.journal).map_err(|e| {
            self.poison(format!("invalid acknowledged transition: {e}"));
            SdkError::analysis(e.to_string())
        })
    }

    pub(crate) fn collect_events_from(&self, first: usize) -> Vec<SessionEvent> {
        self.journal.occurrences()[first..]
            .iter()
            .flat_map(|o| {
                o.projections.iter().map(move |ev| SessionEvent {
                    branch: o.cursor.branch,
                    sequence: o.cursor.sequence,
                    epoch: ev.epoch,
                    probe_id: ev.probe_id,
                    payload: ev.payload.clone(),
                })
            })
            .collect()
    }

    /// Drain all buffered adapter events and object-table updates into the journal.
    pub(crate) fn drain(&mut self, run: Option<(RunUntil, StopReport)>) -> Result<usize> {
        #[cfg(not(unix))]
        {
            let _ = run;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            let first = self.journal.occurrences().len();
            let stop = run.map(|(_, report)| report);
            let events = self.process_mut()?.machine().drain_events().map_err(|e| {
                self.journal.close_gap(Gap::InvalidDrain, stop);
                self.terminate(format!("drain failed: {e}"));
                SdkError::analysis(format!("session drain failed (terminated): {e}"))
            })?;
            let completeness = match run {
                Some((_, report)) if report.events_truncated => {
                    Completeness::Truncated(TruncationReason::EventLimit)
                }
                Some((_, report)) if report.reason == StopReason::StepLimit => {
                    Completeness::Truncated(TruncationReason::StepLimit)
                }
                Some((_, report)) if report.reason == StopReason::Interrupted => {
                    Completeness::Truncated(TruncationReason::EventLimit)
                }
                _ => Completeness::Complete,
            };
            let charge = self.journal.inventory_charge(
                self.process
                    .as_mut()
                    .expect("drained process")
                    .machine()
                    .loaded_objects(),
            );
            let attestation = self
                .process
                .as_mut()
                .expect("drained process")
                .machine()
                .attestation();
            self.note_attestation(&attestation);
            if !events.is_empty() || stop.is_some() || charge != 0 {
                let bytes = 256
                    + charge
                    + events.iter().map(RuntimeEvent::retained_bytes).sum::<usize>();
                self.retain(bytes, stop)?;
            }
            self.journal.record_attestation(&attestation).map_err(|e| {
                self.journal.close_gap(Gap::InvalidDrain, stop);
                self.terminate(format!("invalid attestation report: {e}"));
                SdkError::analysis(e.to_string())
            })?;
            let inventory = self
                .process
                .as_mut()
                .expect("drained process")
                .machine()
                .loaded_objects();
            let last = stop.map(|s| s.epoch).or_else(|| events.last().map(|event| event.epoch));
            self.journal
                .append(events, stop, completeness, Some(inventory))
                .map_err(|e| {
                    self.journal.close_gap(Gap::InvalidDrain, stop);
                    self.terminate(format!("invalid event batch: {e}"));
                    SdkError::analysis(e.to_string())
                })?;
            if let Some(epoch) = last {
                self.last_observation_epoch = self.last_observation_epoch.max(epoch);
            }
            if stop.is_some_and(|s| s.events_truncated)
                && self.process.as_mut().is_some_and(|p| p.machine().version() == ir_protocol::IrpbVersion::V9)
            {
                self.mappings.mark_gap();
            }
            Ok(first)
        }
    }

    pub(crate) fn sync_thread(&mut self, force_bump_if_multithread: bool) -> Result<()> {
        #[cfg(not(unix))]
        {
            let _ = force_bump_if_multithread;
            Ok(())
        }
        #[cfg(unix)]
        {
            if B::NAME != Gdb::NAME || self.process.is_none() {
                return Ok(());
            }
            let res = self.process_mut()?.machine().list_threads();
            match res {
                Ok(list) => {
                    let observed = list.iter().find(|t| t.current).map(|t| t.id.clone());
                    if observed != self.active_thread
                        || (force_bump_if_multithread && (list.len() != 1 || observed.is_none()))
                    {
                        self.thread_epoch = self.thread_epoch.saturating_add(1);
                    }
                    self.active_thread = observed;
                    Ok(())
                }
                Err(e) if is_fatal_transport_error(&e) => {
                    self.poison(format!("transport error querying threads: {e}"));
                    Err(SdkError::analysis(format!(
                        "thread sync failed (terminated): {e}"
                    )))
                }
                Err(_) => {
                    self.thread_epoch = self.thread_epoch.saturating_add(1);
                    self.active_thread = None;
                    Ok(())
                }
            }
        }
    }

    /// Run execution until `until` stops the target.
    pub fn run(&mut self, until: RunUntil) -> Result<StopOutcome> {
        #[cfg(not(unix))]
        {
            let _ = until;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.drain(None)?;
            let report = match self.process_mut()?.machine().run(until) {
                Ok(r) => r,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error during run: {e}"));
                    }
                    return Err(SdkError::analysis(format!("run failed: {e}")));
                }
            };
            let first = self.drain(Some((until, report)))?;
            let events = self.collect_events_from(first);
            let terminal = matches!(report.reason, StopReason::Exited(_) | StopReason::Fault(_));
            if !terminal {
                self.sync_thread(true)?;
            } else {
                self.terminate(format!("{:?}", report.reason));
            }
            let att = self.journal.attestation();
            let cursor = self.journal.cursor();
            Ok(StopOutcome {
                stop: report,
                location: report.location,
                reason: report.reason,
                epoch: report.epoch,
                steps: report.steps,
                events_truncated: report.events_truncated,
                terminated: terminal,
                evidence_level: att.evidence_level,
                code_generation: att.code_generation,
                events,
                branch: cursor.branch,
                sequence: cursor.sequence,
            })
        }
    }

    /// Execute a single step (`RunUntil::Steps(1)`).
    pub fn step(&mut self) -> Result<StopOutcome> {
        self.run(RunUntil::Steps(1))
    }

    /// Execute `steps` steps (`1..=MAX_STEPS`).
    pub fn step_n(&mut self, steps: u64) -> Result<StopOutcome> {
        if steps == 0 || steps > MAX_STEPS {
            return Err(SdkError::invalid_argument(format!(
                "steps must be in 1..={MAX_STEPS}"
            )));
        }
        self.run(RunUntil::Steps(steps))
    }

    /// Run until execution hits `coord`, reusing an existing execution probe or
    /// installing and cleaning up a temporary breakpoint.
    pub fn continue_to_pc(&mut self, coord: Coord) -> Result<StopOutcome> {
        if let Some(existing_id) = self.find_exec_probe(coord) {
            return self.run(RunUntil::Trigger(existing_id));
        }
        if let Some(xfer_id) = self.find_transfer_probe(coord) {
            return Err(SdkError::invalid_argument(format!(
                "cannot continue_to_pc to {:#x}: transfer probe {} already occupies that address; remove it first or step to it",
                coord.addr, xfer_id.0
            )));
        }
        let spec = ProbeSpec {
            trigger: Trigger::Exec(coord),
            projections: Vec::new(),
            mode: ProbeMode::Break,
        };
        let pid = match self.install_probe_raw(spec) {
            Ok(p) => p,
            Err(e) => {
                let pl = &self.journal.contract().placement;
                let hint = if pl.runtime_base != pl.static_base {
                    format!(
                        " (coordinate hint: continue_to_pc uses module coordinates relative to static_base {:#x}; runtime_base is {:#x})",
                        pl.static_base, pl.runtime_base
                    )
                } else {
                    String::new()
                };
                return Err(SdkError::analysis(format!(
                    "install temp breakpoint failed: {e}{hint}"
                )));
            }
        };
        let res = self.run(RunUntil::Trigger(pid));
        #[cfg(unix)]
        if self.process.is_some()
            && let Err(e) = self.process_mut()?.machine().remove(pid)
        {
            self.terminate(format!("failed to remove temp breakpoint {}: {e}", pid.0));
            return Err(SdkError::analysis(format!(
                "session terminated after continue_to_pc: could not remove temporary breakpoint {} at {:#x}: {e}",
                pid.0, coord.addr
            )));
        }
        res
    }

    fn install_probe_raw(&mut self, spec: ProbeSpec) -> Result<ProbeId> {
        #[cfg(not(unix))]
        {
            let _ = spec;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            match self.process_mut()?.machine().install(spec) {
                Ok(p) => Ok(p),
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error installing probe: {e}"));
                    }
                    Err(SdkError::analysis(e.to_string()))
                }
            }
        }
    }

    /// Install an execution, transfer, or memory-watch probe and track it.
    pub fn install_probe(&mut self, spec: ProbeSpec) -> Result<ProbeId> {
        if self.probes.len() >= MAX_PROBES {
            return Err(SdkError::invalid_argument(format!(
                "maximum active probes ({MAX_PROBES}) reached"
            )));
        }
        let kind = match spec.trigger {
            Trigger::Exec(c) | Trigger::CallBoundary(c) => SessionProbeKind::Exec(c),
            Trigger::Transfer { at, .. } => SessionProbeKind::Transfer(at),
            Trigger::MemAccess { .. } => SessionProbeKind::Watch,
        };
        let pid = self.install_probe_raw(spec)?;
        self.probes.insert(pid.0, kind);
        Ok(pid)
    }

    /// Remove a previously installed probe by identifier.
    pub fn remove_probe(&mut self, probe_id: ProbeId) -> Result<()> {
        #[cfg(not(unix))]
        {
            let _ = probe_id;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            if let Err(e) = self.process_mut()?.machine().remove(probe_id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error removing probe: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "could not remove probe {}: {e}",
                    probe_id.0
                )));
            }
            self.probes.remove(&probe_id.0);
            Ok(())
        }
    }

    /// Capture registers and memory spans and record a query-bound snapshot.
    pub fn inspect(&mut self, query: StateQuery) -> Result<SnapshotOutcome> {
        self.inspect_inner(query, false)
    }

    /// Capture registers, memory spans, and the adapter's loaded-object table,
    /// recording a query-bound snapshot.
    pub fn inspect_with_objects(&mut self, query: StateQuery) -> Result<SnapshotOutcome> {
        self.inspect_inner(query, true)
    }

    fn inspect_inner(
        &mut self,
        query: StateQuery,
        include_objects: bool,
    ) -> Result<SnapshotOutcome> {
        #[cfg(not(unix))]
        {
            let _ = (query, include_objects);
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            if query.regs.len() > MAX_REGS_PER_OP {
                return Err(SdkError::invalid_argument(format!(
                    "at most {MAX_REGS_PER_OP} registers per inspect"
                )));
            }
            query
                .validate()
                .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
            let first = self.drain(None)?;
            let snap = match self.process_mut()?.machine().snapshot(&query) {
                Ok(s) => s,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error during snapshot: {e}"));
                    }
                    return Err(SdkError::analysis(format!("snapshot failed: {e}")));
                }
            };
            let mem_bytes: usize = snap.mem.segments().map(|(_, m)| m.bytes.len() + 128).sum();
            let retained = 256
                + snap.regs.len() * 256
                + mem_bytes
                + query.mem_spans.len() * size_of::<MemSpanQuery>();
            self.retain(retained, None)?;
            self.sync_thread(false)?;
            let snapshot_id = self.publish(|j| j.capture(query, snap.clone()))?;
            self.last_observation_epoch = self.last_observation_epoch.max(snap.epoch);
            if B::NAME == Gdb::NAME {
                self.snapshot_threads
                    .insert(snapshot_id.get(), (self.active_thread.clone(), self.thread_epoch));
            }
            let objects = if include_objects {
                self.process_mut()?.machine().loaded_objects().to_vec()
            } else {
                Vec::new()
            };
            let events = self.collect_events_from(first);
            let att = self.journal.attestation();
            let cursor = self.journal.cursor();
            Ok(SnapshotOutcome {
                snapshot_id,
                snapshot: snap,
                branch: cursor.branch,
                sequence: cursor.sequence,
                evidence_level: att.evidence_level,
                code_generation: att.code_generation,
                events,
                objects,
            })
        }
    }

    /// Write raw bytes to runtime address `addr`.
    ///
    /// Overlapping executable code spans permanently advance code generation and
    /// mark evidence [`EvidenceLevel::Diverged`].
    pub fn write_memory(&mut self, addr: u64, bytes: Vec<u8>) -> Result<WriteMemoryOutcome> {
        #[cfg(not(unix))]
        {
            let _ = (addr, bytes);
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            let len = bytes.len();
            if len == 0 || len > MAX_MEM_READ_BYTES as usize {
                return Err(SdkError::invalid_argument(format!(
                    "write length must be in 1..={MAX_MEM_READ_BYTES} bytes"
                )));
            }
            let _ = AddrSpan::new(addr, len as u64)
                .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
            let mut delta = StateDelta::default();
            delta.mem.push((addr, bytes));
            self.drain_before_branch()?;
            let prev_adapter_gen = self.process_mut()?.machine().attestation().code_generation;
            let prev_journal_gen = self.journal.attestation().code_generation;
            if let Err(e) = self.process_mut()?.machine().apply(&delta) {
                let overlapped_exec = self.record_raw_code_mutation(addr, len);
                if overlapped_exec {
                    self.diverged_or_mutated_code = true;
                }
                let mut att = self
                    .process
                    .as_mut()
                    .map(|proc| proc.machine().attestation())
                    .unwrap_or_else(|| self.journal.attestation().clone());
                self.note_attestation(&att);
                if overlapped_exec || att.evidence_level == EvidenceLevel::Diverged {
                    att = make_diverged_attestation(
                        &att,
                        att.code_generation,
                        format!("write_memory failed over executable memory at {addr:#x}: {e}"),
                    );
                }
                let _ = self.journal.record_attestation(&att);
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error writing memory: {e}"));
                }
                let att = self.journal.attestation();
                return Err(SdkError::analysis(format!(
                    "write_memory failed for {len} bytes at {addr:#x}: {e} (evidence_level={}, code_generation={}); check live memory before retrying, as some bytes may have changed",
                    att.evidence_level.as_str(),
                    att.code_generation.0
                )));
            }
            let overlapped_exec = self.record_raw_code_mutation(addr, len);
            let mut att = self.process_mut()?.machine().attestation();
            self.note_attestation(&att);
            let (scope, scope_kind) = if att.code_generation != prev_adapter_gen || overlapped_exec {
                self.diverged_or_mutated_code = true;
                let bumped = prev_journal_gen
                    .next()
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
                let new_gen = att.code_generation.max(bumped);
                att.code_generation = new_gen;
                if att.evidence_level != EvidenceLevel::Diverged {
                    att = make_diverged_attestation(
                        &att,
                        new_gen,
                        format!("write_memory mutated executable memory at {addr:#x}"),
                    );
                }
                (
                    MutationScope::Code {
                        new_generation: new_gen,
                    },
                    MutationScopeKind::Code,
                )
            } else {
                (MutationScope::DataOnly, MutationScopeKind::DataOnly)
            };
            if let Err(err) = self.retain(512 + len, None) {
                if scope_kind == MutationScopeKind::Code
                    || att.evidence_level == EvidenceLevel::Diverged
                {
                    let _ = self.journal.record_attestation(&att);
                }
                return Err(err);
            }
            let cursor = self.publish(|j| j.apply_scoped(delta, scope, &att))?;
            let final_att = self.journal.attestation();
            Ok(WriteMemoryOutcome {
                branch: cursor.branch,
                sequence: cursor.sequence,
                mutation_scope: scope_kind,
                evidence_level: final_att.evidence_level,
                code_generation: final_att.code_generation,
            })
        }
    }

    /// Write register values via a validated [`StateDelta`].
    pub fn write_regs(&mut self, delta: StateDelta) -> Result<WriteRegsOutcome> {
        #[cfg(not(unix))]
        {
            let _ = delta;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            if !delta.mem.is_empty() || !delta.inputs.is_empty() {
                return Err(SdkError::invalid_argument(
                    "write_regs accepts register edits only (mem and inputs must be empty)",
                ));
            }
            let count = delta.regs.len();
            if count == 0 {
                return Err(SdkError::invalid_argument(
                    "write_regs requires at least one register",
                ));
            }
            if count > MAX_REGS_PER_OP {
                return Err(SdkError::invalid_argument(format!(
                    "at most {MAX_REGS_PER_OP} registers per write_regs"
                )));
            }
            self.drain_before_branch()?;
            let prev_adapter_gen = self.process_mut()?.machine().attestation().code_generation;
            let prev_journal_gen = self.journal.attestation().code_generation;
            if let Err(e) = self.process_mut()?.machine().apply(&delta) {
                if let Some(proc) = self.process.as_mut() {
                    let att = proc.machine().attestation();
                    self.note_attestation(&att);
                    let _ = self.journal.record_attestation(&att);
                }
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error writing registers: {e}"));
                }
                let att = self.journal.attestation();
                return Err(SdkError::analysis(format!(
                    "write_regs failed for {count} registers: {e} (evidence_level={}, code_generation={}); check live registers before retrying, as some values may have changed",
                    att.evidence_level.as_str(),
                    att.code_generation.0
                )));
            }
            let mut att = self.process_mut()?.machine().attestation();
            self.note_attestation(&att);
            let scope = if att.code_generation != prev_adapter_gen {
                self.diverged_or_mutated_code = true;
                let bumped = prev_journal_gen
                    .next()
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
                let new_gen = att.code_generation.max(bumped);
                att = make_diverged_attestation(
                    &att,
                    new_gen,
                    format!("write_regs mutated code generation to {}", new_gen.0),
                );
                MutationScope::Code {
                    new_generation: new_gen,
                }
            } else {
                MutationScope::DataOnly
            };
            if let Err(err) = self.retain(256 + count * 128, None) {
                if matches!(scope, MutationScope::Code { .. })
                    || att.evidence_level == EvidenceLevel::Diverged
                {
                    let _ = self.journal.record_attestation(&att);
                }
                return Err(err);
            }
            let cursor = self.publish(|j| j.apply_scoped(delta, scope, &att))?;
            let final_att = self.journal.attestation();
            Ok(WriteRegsOutcome {
                count,
                branch: cursor.branch,
                sequence: cursor.sequence,
                evidence_level: final_att.evidence_level,
                code_generation: final_att.code_generation,
            })
        }
    }

    fn record_checkpoint_handle(&mut self, id: CheckpointId) -> Result<Checkpoint> {
        let token = self.next_checkpoint_token;
        self.next_checkpoint_token = token
            .checked_add(1)
            .ok_or_else(|| SdkError::analysis("checkpoint token counter exhausted"))?;
        self.live_checkpoints.insert(id.0, token);
        self.checkpoint_revisions
            .insert(id.0, (self.active_revision, self.active_patches.clone()));
        Ok(Checkpoint {
            owner: self.owner_id,
            id,
            token,
        })
    }

    fn validate_checkpoint(&self, ck: &Checkpoint) -> Result<Option<[u8; 32]>> {
        if ck.owner != self.owner_id {
            return Err(SdkError::invalid_argument(
                "checkpoint handle belongs to a different runtime session",
            ));
        }
        if self.live_checkpoints.get(&ck.id.0).copied() != Some(ck.token) {
            return Err(SdkError::invalid_argument(format!(
                "checkpoint {} handle is stale or already released",
                ck.id.0
            )));
        }
        self.journal
            .binding(ck.id)
            .map(|b| b.revision)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))
    }

    fn stage_checkpoint_image(
        &self,
        ck: &Checkpoint,
        saved_journal_revision: Option<[u8; 32]>,
    ) -> Result<Option<(AdmittedImage, RevisionId, PatchSet)>> {
        let Some((saved_rev, saved_patches)) = self.checkpoint_revisions.get(&ck.id.0) else {
            return Err(SdkError::analysis(format!(
                "checkpoint {} is missing saved revision metadata",
                ck.id.0
            )));
        };
        let expected_journal_rev = (!saved_rev.is_base()).then_some(*saved_rev.as_bytes());
        if expected_journal_rev != saved_journal_revision {
            return Err(SdkError::analysis(format!(
                "checkpoint {} revision metadata disagrees with journal binding",
                ck.id.0
            )));
        }
        if *saved_rev == self.active_revision {
            return Ok(None);
        }
        let rebuilt = self
            .base_image
            .with_patch_set(saved_patches.clone())
            .map_err(SdkError::Patch)?;
        if rebuilt.revision_id() != *saved_rev {
            return Err(SdkError::analysis(format!(
                "checkpoint {} revision id mismatch: expected {}, rebuilt {}",
                ck.id.0,
                saved_rev.short(),
                rebuilt.revision_id().short()
            )));
        }
        Ok(Some((
            rebuilt.into_admitted(),
            *saved_rev,
            saved_patches.clone(),
        )))
    }

    /// Capture an in-session reversible checkpoint on backends supporting rewind.
    ///
    /// Note that in-session checkpoints are ephemeral rollback handles distinct
    /// from GBA save RAM files and input emulator save-state files.
    pub fn checkpoint(&mut self) -> Result<Checkpoint> {
        #[cfg(not(unix))]
        {
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.drain(None)?;
            let ck = match self.process_mut()?.machine().checkpoint() {
                Ok(c) => c,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error checkpointing: {e}"));
                    }
                    return Err(SdkError::analysis(format!("checkpoint failed: {e}")));
                }
            };
            self.publish(|j| j.checkpoint(ck))?;
            self.record_checkpoint_handle(ck)
        }
    }

    /// Restore a previously captured in-session checkpoint.
    ///
    /// Rejects foreign, released, or missing checkpoint handles before issuing
    /// any backend RPC. When the checkpoint revision differs from the active
    /// revision, stages and validates the rebuilt admitted image before
    /// restoring backend state and installs `(image, active_revision,
    /// active_patches)` atomically only after restore and journal publication
    /// succeed. Code generation remains monotonic and evidence levels remain
    /// conservative.
    pub fn restore(&mut self, ck: &Checkpoint) -> Result<(BranchId, Sequence)> {
        #[cfg(not(unix))]
        {
            let _ = ck;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            let saved_journal_rev = self.validate_checkpoint(ck)?;
            let staged = self.stage_checkpoint_image(ck, saved_journal_rev)?;
            self.drain_before_branch()?;
            if let Err(e) = self.process_mut()?.machine().restore_after_drain(ck.id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error restoring: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "could not restore checkpoint {}: {e}",
                    ck.id.0
                )));
            }
            self.retain(256, None)?;
            let cursor = self.publish(|j| j.restore(ck.id))?;
            if let Some((rebuilt_image, saved_rev, saved_patches)) = staged {
                self.image = rebuilt_image;
                self.active_revision = saved_rev;
                self.active_patches = saved_patches;
            }
            Ok((cursor.branch, cursor.sequence))
        }
    }

    /// Release a previously captured in-session checkpoint.
    ///
    /// Rejects foreign, released, or missing checkpoint handles before issuing
    /// any backend RPC.
    pub fn release_checkpoint(&mut self, ck: &Checkpoint) -> Result<()> {
        #[cfg(not(unix))]
        {
            let _ = ck;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.validate_checkpoint(ck)?;
            self.drain(None)?;
            if let Err(e) = self.process_mut()?.machine().release_checkpoint(ck.id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error releasing checkpoint: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "could not release checkpoint {}: {e}",
                    ck.id.0
                )));
            }
            self.publish(|j| j.release(ck.id))?;
            self.live_checkpoints.remove(&ck.id.0);
            self.checkpoint_revisions.remove(&ck.id.0);
            Ok(())
        }
    }

    /// List threads currently exposed by the attached backend.
    pub fn list_threads(&mut self) -> Result<Vec<ThreadInfo>> {
        #[cfg(not(unix))]
        {
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            match self.process_mut()?.machine().list_threads() {
                Ok(list) => Ok(list),
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error listing threads: {e}"));
                    }
                    Err(SdkError::analysis(format!("list_threads failed: {e}")))
                }
            }
        }
    }

    /// Select the active thread on backends supporting multi-thread control.
    pub fn select_thread(&mut self, thread_id: &str) -> Result<()> {
        #[cfg(not(unix))]
        {
            let _ = thread_id;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            validate_thread_id(thread_id).map_err(|e| SdkError::invalid_argument(e.to_string()))?;
            self.drain(None)?;
            if let Err(e) = self.process_mut()?.machine().select_thread(thread_id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error selecting thread: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "select_thread failed for {thread_id:?}: {e}"
                )));
            }
            let att = self.process_mut()?.machine().attestation();
            if B::NAME == Gdb::NAME && self.active_thread.as_deref() != Some(thread_id) {
                self.thread_epoch = self.thread_epoch.saturating_add(1);
                self.active_thread = Some(thread_id.to_owned());
            }
            self.publish(|j| j.record_attestation(&att))?;
            Ok(())
        }
    }

    /// Interrupt a running target and record conservative attestation.
    pub fn interrupt(&mut self) -> Result<InterruptOutcome> {
        #[cfg(not(unix))]
        {
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.drain(None)?;
            let report = match self.process_mut()?.machine().interrupt() {
                Ok(r) => r,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error interrupting session: {e}"));
                    }
                    return Err(SdkError::analysis(format!(
                        "interrupt failed: {e}; check whether the target is still running"
                    )));
                }
            };
            let att = self.process_mut()?.machine().attestation();
            self.last_observation_epoch = self.last_observation_epoch.max(report.epoch);
            self.sync_thread(false)?;
            self.publish(|j| j.record_attestation(&att))?;
            let merged = self.journal.attestation();
            let cursor = self.journal.cursor();
            Ok(InterruptOutcome {
                stop: report,
                evidence_level: merged.evidence_level,
                code_generation: merged.code_generation,
                branch: cursor.branch,
                sequence: cursor.sequence,
            })
        }
    }

    /// Read-only comparison between live executable memory and the bound base image
    /// plus active patch revision.
    pub(crate) fn diff_live_inner(&mut self, max_bytes: usize) -> Result<LiveDiffReport> {
        #[cfg(not(unix))]
        {
            let _ = max_bytes;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            if max_bytes == 0 || max_bytes > MAX_MEM_READ_BYTES as usize {
                return Err(SdkError::invalid_argument(format!(
                    "max_bytes must be in 1..={MAX_MEM_READ_BYTES}"
                )));
            }
            let placement = self.journal.contract().placement.clone();
            let exec_slices = base_exec_slices(&self.base_image);
            let mut windows: Vec<(u64, Vec<u8>)> = Vec::new();
            let mut covered: Vec<(u64, u64)> = Vec::new();
            let mut used = 0usize;
            let mut omitted_tracked_bytes = 0usize;
            for edit in self.active_patches.edits() {
                let s = edit.addr();
                let len = edit.original().len();
                let avail = max_bytes.saturating_sub(used);
                if avail == 0 {
                    omitted_tracked_bytes = omitted_tracked_bytes.saturating_add(len);
                    continue;
                }
                let take = len.min(avail);
                if take < len {
                    omitted_tracked_bytes = omitted_tracked_bytes.saturating_add(len - take);
                }
                windows.push((s, edit.original()[..take].to_vec()));
                covered.push((s, s.saturating_add(take as u64)));
                used += take;
            }
            covered.sort_unstable();
            let mut push_subtracted = |seg_start: u64, seg_bytes: &[u8], is_tracked: bool| {
                let seg_end = seg_start.saturating_add(seg_bytes.len() as u64);
                let mut cur = seg_start;
                let mut added = Vec::new();
                for &(cs, ce) in &covered {
                    if ce <= cur || cs >= seg_end {
                        continue;
                    }
                    if cs > cur {
                        let piece_len = (cs - cur) as usize;
                        let avail = max_bytes.saturating_sub(used);
                        if avail == 0 {
                            if is_tracked {
                                omitted_tracked_bytes =
                                    omitted_tracked_bytes.saturating_add(piece_len);
                            }
                        } else {
                            let take = piece_len.min(avail);
                            if is_tracked && take < piece_len {
                                omitted_tracked_bytes =
                                    omitted_tracked_bytes.saturating_add(piece_len - take);
                            }
                            let off = (cur - seg_start) as usize;
                            windows.push((cur, seg_bytes[off..off + take].to_vec()));
                            added.push((cur, cur.saturating_add(take as u64)));
                            used += take;
                        }
                    }
                    cur = cur.max(ce);
                    if cur >= seg_end {
                        break;
                    }
                }
                if cur < seg_end {
                    let piece_len = (seg_end - cur) as usize;
                    let avail = max_bytes.saturating_sub(used);
                    if avail == 0 {
                        if is_tracked {
                            omitted_tracked_bytes =
                                omitted_tracked_bytes.saturating_add(piece_len);
                        }
                    } else {
                        let take = piece_len.min(avail);
                        if is_tracked && take < piece_len {
                            omitted_tracked_bytes =
                                omitted_tracked_bytes.saturating_add(piece_len - take);
                        }
                        let off = (cur - seg_start) as usize;
                        windows.push((cur, seg_bytes[off..off + take].to_vec()));
                        added.push((cur, cur.saturating_add(take as u64)));
                        used += take;
                    }
                }
                if !added.is_empty() {
                    covered.extend(added);
                    covered.sort_unstable();
                }
            };
            for &RawCodeMutationSpan {
                start: mut_start,
                len: mut_len,
            } in &self.raw_code_mutations
            {
                let mut_end = mut_start.saturating_add(mut_len);
                for &(seg_start, seg_bytes) in &exec_slices {
                    let seg_end = seg_start.saturating_add(seg_bytes.len() as u64);
                    let ov_start = mut_start.max(seg_start);
                    let ov_end = mut_end.min(seg_end);
                    if ov_end <= ov_start {
                        continue;
                    }
                    let off = (ov_start - seg_start) as usize;
                    let len = (ov_end - ov_start) as usize;
                    push_subtracted(ov_start, &seg_bytes[off..off + len], true);
                }
            }
            for &(seg_start, seg_bytes) in &exec_slices {
                push_subtracted(seg_start, seg_bytes, false);
            }
            let active_map = active_patch_byte_map(&self.active_patches);
            self.drain(None)?;
            let mut diffs = Vec::new();
            let mut scanned_bytes = 0usize;
            let mut skipped_spans = 0usize;
            let mut observed_drift_addr: Option<u64> = None;
            for (static_start, base_bytes) in windows {
                let Ok(rt_start) = self.to_runtime_addr(static_start) else {
                    skipped_spans += 1;
                    continue;
                };
                let Ok(span) = AddrSpan::new(rt_start, base_bytes.len() as u64) else {
                    skipped_spans += 1;
                    continue;
                };
                let query = StateQuery {
                    regs: Vec::new(),
                    mem_spans: vec![MemSpanQuery::Absolute(span)],
                };
                let snap = match self.process_mut()?.machine().snapshot(&query) {
                    Ok(s) => s,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            self.poison(format!("transport error during diff_live: {e}"));
                        }
                        return Err(SdkError::analysis(format!(
                            "diff_live read failed at {rt_start:#x}: {e}"
                        )));
                    }
                };
                self.last_observation_epoch = self.last_observation_epoch.max(snap.epoch);
                let live: Vec<u8> = match snap.mem.segments().find_map(|(s, seg)| {
                    let off = usize::try_from(rt_start.checked_sub(s)?).ok()?;
                    seg.bytes.get(off..off + base_bytes.len()).map(<[u8]>::to_vec)
                }) {
                    Some(b) => b,
                    None => {
                        skipped_spans += 1;
                        continue;
                    }
                };
                scanned_bytes += base_bytes.len();
                let expected_bytes =
                    runtime_exec_expected_bytes(&self.base_image, static_start, &base_bytes, &placement);
                let mut i = 0usize;
                while i < base_bytes.len() {
                    let Some(base_exp) = expected_bytes[i] else {
                        skipped_spans += 1;
                        while i < base_bytes.len() && expected_bytes[i].is_none() {
                            i += 1;
                        }
                        continue;
                    };
                    let s_addr = static_start + i as u64;
                    let active_exp = active_map.get(&s_addr).copied().unwrap_or(base_exp);
                    if live[i] == base_exp && live[i] == active_exp {
                        i += 1;
                        continue;
                    }
                    let classify = |idx: usize, base_b: u8| -> LiveDiffKind {
                        let sa = static_start + idx as u64;
                        let act_b = active_map.get(&sa).copied().unwrap_or(base_b);
                        if live[idx] != act_b {
                            if active_map.contains_key(&sa) && live[idx] == base_b {
                                LiveDiffKind::RevertedActivePatch
                            } else {
                                LiveDiffKind::Unknown
                            }
                        } else {
                            LiveDiffKind::MatchesActivePatch
                        }
                    };
                    let run_start = i;
                    let cls = classify(i, base_exp);
                    if cls != LiveDiffKind::MatchesActivePatch && observed_drift_addr.is_none() {
                        observed_drift_addr = Some(s_addr);
                        let prev_att = self.journal.attestation();
                        let diverged = AttestationReport {
                            evidence_level: EvidenceLevel::Diverged,
                            code_generation: prev_att.code_generation,
                            verified_bytes: 0,
                            total_exec_bytes: prev_att.total_exec_bytes,
                            detail: Some(truncate_attestation_detail(format!(
                                "diff_live observed drift from active revision at {s_addr:#x}"
                            ))),
                        };
                        let _ = self.journal.record_attestation(&diverged);
                        self.diverged_or_mutated_code = true;
                    }
                    i += 1;
                    while i < base_bytes.len() {
                        let Some(nb) = expected_bytes[i] else {
                            break;
                        };
                        let na = active_map
                            .get(&(static_start + i as u64))
                            .copied()
                            .unwrap_or(nb);
                        if live[i] == nb && live[i] == na {
                            break;
                        }
                        let ncls = classify(i, nb);
                        if ncls != cls {
                            break;
                        }
                        if ncls != LiveDiffKind::MatchesActivePatch && observed_drift_addr.is_none()
                        {
                            let drift_sa = static_start + i as u64;
                            observed_drift_addr = Some(drift_sa);
                            let prev_att = self.journal.attestation();
                            let diverged = AttestationReport {
                                evidence_level: EvidenceLevel::Diverged,
                                code_generation: prev_att.code_generation,
                                verified_bytes: 0,
                                total_exec_bytes: prev_att.total_exec_bytes,
                                detail: Some(truncate_attestation_detail(format!(
                                    "diff_live observed drift from active revision at {drift_sa:#x}"
                                ))),
                            };
                            let _ = self.journal.record_attestation(&diverged);
                            self.diverged_or_mutated_code = true;
                        }
                        i += 1;
                    }
                    let base_run = expected_bytes[run_start..i]
                        .iter()
                        .map(|b| b.expect("checked Some"))
                        .collect::<Vec<u8>>();
                    diffs.push(LiveDiffEntry {
                        static_addr: static_start + run_start as u64,
                        runtime_addr: rt_start + run_start as u64,
                        base_bytes: base_run,
                        live_bytes: live[run_start..i].to_vec(),
                        kind: cls,
                    });
                }
            }
            let att = self.journal.attestation();
            Ok(LiveDiffReport {
                revision_id: self.active_revision,
                evidence_level: att.evidence_level,
                code_generation: att.code_generation,
                scanned_bytes,
                skipped_spans,
                omitted_tracked_bytes,
                diffs,
            })
        }
    }

    pub(crate) fn apply_revision_inner(
        &mut self,
        target_rev_id: RevisionId,
        target_patches: &PatchSet,
        rev_base_sha1: &str,
        rev_static_base: u64,
        expected_live_revision_id: Option<RevisionId>,
        from_observed: bool,
    ) -> Result<MutationOutcome> {
        #[cfg(not(unix))]
        {
            let _ = (
                target_rev_id,
                target_patches,
                rev_base_sha1,
                rev_static_base,
                expected_live_revision_id,
                from_observed,
            );
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            if let Some(exp_id) = expected_live_revision_id
                && exp_id != self.active_revision
            {
                return Err(SdkError::invalid_argument(format!(
                    "expected_live_revision_id mismatch: expected {}, session active revision is {}",
                    exp_id.short(),
                    self.active_revision.short()
                )));
            }
            if !target_rev_id.is_base() && rev_base_sha1 != self.base_image.digest() {
                return Err(SdkError::invalid_argument(format!(
                    "revision {} base SHA-1 {rev_base_sha1} does not match session base image {}",
                    target_rev_id.short(),
                    self.base_image.digest()
                )));
            }
            if !target_rev_id.is_base() && rev_static_base != self.base_image.load_base() {
                return Err(SdkError::invalid_argument(format!(
                    "revision {} static_base {rev_static_base:#x} does not match session base load base {:#x}",
                    target_rev_id.short(),
                    self.base_image.load_base()
                )));
            }
            let validated = self
                .base_image
                .with_patch_set(target_patches.clone())
                .map_err(SdkError::Patch)?;
            if validated.revision_id() != target_rev_id {
                return Err(SdkError::invalid_argument(format!(
                    "revision id mismatch after binding: expected {}, got {}",
                    target_rev_id.short(),
                    validated.revision_id().short()
                )));
            }
            if self.raw_code_mutations_overflow {
                return Err(SdkError::analysis(
                    "cannot apply_revision: too many code writes to track every change; restore a known target image before starting a new session",
                ));
            }
            let placement = self.journal.contract().placement.clone();
            let (preflight_runs, mut write_runs) = compute_patch_transition_runs_with_raw(
                &self.active_patches,
                target_patches,
                &self.raw_code_mutations,
                &self.base_image,
                &placement,
            )?;
            let max_chunk_bytes = MAX_MEM_READ_BYTES as usize;
            let mut rt_preflight = Vec::with_capacity(preflight_runs.len());
            for PatchTransitionRun {
                static_addr,
                expected_current: expected_cur,
                target_bytes,
            } in preflight_runs
            {
                let mut off = 0usize;
                while off < expected_cur.len() {
                    let take = (expected_cur.len() - off).min(max_chunk_bytes);
                    let chunk_sa = static_addr + off as u64;
                    let rt_addr = self.to_runtime_addr(chunk_sa)?;
                    let span = AddrSpan::new(rt_addr, take as u64)
                        .map_err(|e| SdkError::analysis(e.to_string()))?;
                    rt_preflight.push((
                        rt_addr,
                        chunk_sa,
                        expected_cur[off..off + take].to_vec(),
                        target_bytes[off..off + take].to_vec(),
                        span,
                    ));
                    off += take;
                }
            }
            self.drain(None)?;
            let mut observed_writes: Vec<PatchTransitionRun> = Vec::new();
            let mut saw_observed_mismatch = false;
            let mut batch_start = 0usize;
            while batch_start < rt_preflight.len() {
                let mut batch_bytes = 0usize;
                let mut batch_end = batch_start;
                while batch_end < rt_preflight.len()
                    && (batch_end - batch_start) < MAX_PREFLIGHT_SPANS_PER_BATCH
                {
                    let sz = rt_preflight[batch_end].2.len();
                    if batch_end > batch_start
                        && batch_bytes.saturating_add(sz) > max_chunk_bytes
                    {
                        break;
                    }
                    batch_bytes = batch_bytes.saturating_add(sz);
                    batch_end += 1;
                }
                let chunk = &rt_preflight[batch_start..batch_end];
                batch_start = batch_end;
                let query = StateQuery {
                    regs: Vec::new(),
                    mem_spans: chunk
                        .iter()
                        .map(|(_, _, _, _, span)| MemSpanQuery::Absolute(*span))
                        .collect(),
                };
                let snap = match self.process_mut()?.machine().snapshot(&query) {
                    Ok(s) => s,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            self.poison(format!(
                                "transport error during apply_revision preflight: {e}"
                            ));
                        }
                        return Err(SdkError::analysis(format!(
                            "apply_revision preflight read failed: {e}; no patch bytes were written"
                        )));
                    }
                };
                self.last_observation_epoch = self.last_observation_epoch.max(snap.epoch);
                for &(rt_addr, static_addr, ref expected_cur, ref target_bytes, _) in chunk {
                    let mut obs_run = Vec::with_capacity(expected_cur.len());
                    for (off, &exp_byte) in expected_cur.iter().enumerate() {
                        let target_addr = rt_addr.wrapping_add(off as u64);
                        let got = snap
                            .mem
                            .segments()
                            .find_map(|(start, seg)| {
                                let idx = usize::try_from(target_addr.checked_sub(start)?).ok()?;
                                seg.bytes.get(idx).copied()
                            })
                            .ok_or_else(|| {
                                SdkError::analysis(format!(
                                    "apply_revision preflight missing byte at {rt_addr:#x}+{off:#x}"
                                ))
                            })?;
                        obs_run.push(got);
                        if got != exp_byte {
                            if !saw_observed_mismatch {
                                saw_observed_mismatch = true;
                                let prev_att = self.journal.attestation();
                                let diverged = AttestationReport {
                                    evidence_level: EvidenceLevel::Diverged,
                                    code_generation: prev_att.code_generation,
                                    verified_bytes: 0,
                                    total_exec_bytes: prev_att.total_exec_bytes,
                                    detail: Some(truncate_attestation_detail(format!(
                                        "apply_revision preflight mismatch at {static_addr:#x}+{off:#x}"
                                    ))),
                                };
                                let _ = self.journal.record_attestation(&diverged);
                                self.diverged_or_mutated_code = true;
                            }
                            if !from_observed {
                                let prev_rev = self.active_revision;
                                self.record_revision_event(RevisionRecord {
                                    requested_revision_id: target_rev_id,
                                    previous_revision_id: prev_rev,
                                    from_observed: false,
                                    status: RevisionRecordStatus::PreflightMismatch,
                                    changed_bytes: None,
                                    runs: None,
                                    applied_runs: None,
                                    mismatch_location: Some((static_addr, off)),
                                    error: None,
                                });
                                let att = self.journal.attestation();
                                return Ok(MutationOutcome::PreflightMismatch {
                                    requested_revision_id: target_rev_id,
                                    previous_revision_id: prev_rev,
                                    static_addr,
                                    offset: off,
                                    runtime_addr: target_addr,
                                    expected: exp_byte,
                                    remote: got,
                                    evidence_level: att.evidence_level,
                                    code_generation: att.code_generation,
                                });
                            }
                        }
                    }
                    if from_observed {
                        let mut i = 0usize;
                        while i < target_bytes.len() {
                            if obs_run[i] == target_bytes[i] {
                                i += 1;
                                continue;
                            }
                            let start_i = i;
                            while i < target_bytes.len() && obs_run[i] != target_bytes[i] {
                                i += 1;
                            }
                            observed_writes.push(PatchTransitionRun {
                                static_addr: static_addr + start_i as u64,
                                expected_current: obs_run[start_i..i].to_vec(),
                                target_bytes: target_bytes[start_i..i].to_vec(),
                            });
                        }
                    }
                }
            }
            if from_observed {
                write_runs = observed_writes;
            }
            let mut rt_writes = Vec::with_capacity(write_runs.len());
            let mut total_changed = 0usize;
            for PatchTransitionRun {
                static_addr,
                target_bytes: next_bytes,
                ..
            } in write_runs
            {
                let mut off = 0usize;
                while off < next_bytes.len() {
                    let take = (next_bytes.len() - off).min(max_chunk_bytes);
                    let rt_addr = self.to_runtime_addr(static_addr + off as u64)?;
                    let _ = AddrSpan::new(rt_addr, take as u64)
                        .map_err(|e| SdkError::analysis(e.to_string()))?;
                    total_changed += take;
                    rt_writes.push((rt_addr, next_bytes[off..off + take].to_vec()));
                    off += take;
                }
            }
            // Preflight snapshots can enqueue notifications on the old branch.
            // Cut once before the first write or a metadata-only publication.
            if !rt_writes.is_empty() || self.active_revision != target_rev_id {
                self.cut_mappings_before_branch()?;
            }
            if rt_writes.is_empty() {
                let prev_rev = self.active_revision;
                if prev_rev != target_rev_id {
                    let prev_gen = self.journal.attestation().code_generation;
                    let new_gen = prev_gen
                        .next()
                        .map_err(|e| SdkError::analysis(e.to_string()))?;
                    let prev_att = self.journal.attestation();
                    let att = AttestationReport {
                        evidence_level: EvidenceLevel::Diverged,
                        code_generation: new_gen,
                        verified_bytes: 0,
                        total_exec_bytes: prev_att.total_exec_bytes,
                        detail: Some(truncate_attestation_detail(format!(
                            "apply_revision transitioned session metadata to {} without byte writes",
                            target_rev_id.short()
                        ))),
                    };
                    let next_rev_bytes =
                        (!target_rev_id.is_base()).then_some(*target_rev_id.as_bytes());
                    self.retain(512, None)?;
                    self.journal
                        .apply_revision_scoped(
                            StateDelta::default(),
                            new_gen,
                            next_rev_bytes,
                            &att,
                        )
                        .map_err(|e| SdkError::analysis(e.to_string()))?;
                    self.diverged_or_mutated_code = true;
                    self.image = validated.into_admitted();
                    self.active_revision = target_rev_id;
                    self.active_patches = target_patches.clone();
                }
                if !self.raw_code_mutations_overflow {
                    self.raw_code_mutations.clear();
                }
                let is_noop = prev_rev == target_rev_id;
                self.record_revision_event(RevisionRecord {
                    requested_revision_id: target_rev_id,
                    previous_revision_id: prev_rev,
                    from_observed,
                    status: if is_noop {
                        RevisionRecordStatus::NoOp
                    } else {
                        RevisionRecordStatus::MetadataTransition
                    },
                    changed_bytes: Some(0),
                    runs: None,
                    applied_runs: None,
                    mismatch_location: None,
                    error: None,
                });
                let att = self.journal.attestation();
                return Ok(if is_noop {
                    MutationOutcome::NoOp {
                        revision_id: self.active_revision,
                        previous_revision_id: prev_rev,
                        from_observed,
                        evidence_level: att.evidence_level,
                        code_generation: att.code_generation,
                    }
                } else {
                    MutationOutcome::MetadataOnly {
                        revision_id: self.active_revision,
                        previous_revision_id: prev_rev,
                        from_observed,
                        evidence_level: att.evidence_level,
                        code_generation: att.code_generation,
                    }
                });
            }
            let run_count = rt_writes.len();
            let prev_gen = self.journal.attestation().code_generation;
            let _ = prev_gen
                .next()
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            self.retain(512 + total_changed + run_count.saturating_mul(64), None)?;
            let mut applied_delta = StateDelta::default();
            let mut max_seen_gen = prev_gen;
            let mut write_err = None;
            let mut w_start = 0usize;
            while w_start < rt_writes.len() {
                let mut w_bytes = 0usize;
                let mut w_end = w_start;
                while w_end < rt_writes.len() && (w_end - w_start) < MAX_WRITE_RUNS_PER_BATCH {
                    let sz = rt_writes[w_end].1.len();
                    if w_end > w_start && w_bytes.saturating_add(sz) > max_chunk_bytes {
                        break;
                    }
                    w_bytes = w_bytes.saturating_add(sz);
                    w_end += 1;
                }
                let chunk = &rt_writes[w_start..w_end];
                w_start = w_end;
                let mut chunk_delta = StateDelta::default();
                for (rt_addr, next_bytes) in chunk {
                    chunk_delta.mem.push((*rt_addr, next_bytes.clone()));
                }
                self.diverged_or_mutated_code = true;
                match self.process_mut()?.machine().apply(&chunk_delta) {
                    Ok(()) => {
                        let chunk_att = self.process_mut()?.machine().attestation();
                        if chunk_att.code_generation > max_seen_gen {
                            max_seen_gen = chunk_att.code_generation;
                        }
                        applied_delta.mem.extend(chunk_delta.mem);
                    }
                    Err(e) => {
                        write_err = Some(e);
                        break;
                    }
                }
            }
            if let Some(e) = write_err {
                let applied_runs = applied_delta.mem.len();
                let mut att = self
                    .process
                    .as_mut()
                    .map(|proc| proc.machine().attestation())
                    .unwrap_or_else(|| self.journal.attestation().clone());
                if applied_runs > 0 {
                    let partial_gen = max_seen_gen.max(att.code_generation);
                    let partial_gen = if partial_gen > prev_gen {
                        partial_gen
                    } else {
                        prev_gen.next().unwrap_or(prev_gen)
                    };
                    att = make_diverged_attestation(
                        &att,
                        partial_gen,
                        format!("partial apply_revision failure after {applied_runs} run(s): {e}"),
                    );
                    let _ = self.journal.apply_scoped(
                        applied_delta,
                        MutationScope::Code {
                            new_generation: partial_gen,
                        },
                        &att,
                    );
                } else {
                    let uncertain_gen = max_seen_gen.max(att.code_generation).max(prev_gen);
                    att = make_diverged_attestation(
                        &att,
                        uncertain_gen,
                        format!("uncertain apply_revision failure before confirmation: {e}"),
                    );
                    self.diverged_or_mutated_code = true;
                    let _ = self.journal.record_attestation(&att);
                }
                let prev_rev = self.active_revision;
                self.record_revision_event(RevisionRecord {
                    requested_revision_id: target_rev_id,
                    previous_revision_id: prev_rev,
                    from_observed,
                    status: if applied_runs > 0 {
                        RevisionRecordStatus::Partial
                    } else {
                        RevisionRecordStatus::Failed
                    },
                    changed_bytes: None,
                    runs: None,
                    applied_runs: Some(applied_runs),
                    mismatch_location: None,
                    error: Some(e.to_string()),
                });
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error applying revision: {e}"));
                }
                let att = self.journal.attestation();
                return Ok(if applied_runs > 0 {
                    MutationOutcome::Partial {
                        requested_revision_id: target_rev_id,
                        previous_revision_id: prev_rev,
                        from_observed,
                        applied_runs,
                        error: e.to_string(),
                        evidence_level: att.evidence_level,
                        code_generation: att.code_generation,
                    }
                } else {
                    MutationOutcome::Uncertain {
                        requested_revision_id: target_rev_id,
                        previous_revision_id: prev_rev,
                        from_observed,
                        error: e.to_string(),
                        evidence_level: att.evidence_level,
                        code_generation: att.code_generation,
                    }
                });
            }
            let delta = applied_delta;
            let mut att = self.process_mut()?.machine().attestation();
            let new_gen = if max_seen_gen > prev_gen {
                max_seen_gen
            } else if att.code_generation > prev_gen {
                att.code_generation
            } else {
                prev_gen
                    .next()
                    .map_err(|e| SdkError::analysis(e.to_string()))?
            };
            att.code_generation = new_gen;
            if att.evidence_level != EvidenceLevel::Diverged {
                att = AttestationReport {
                    evidence_level: EvidenceLevel::Diverged,
                    code_generation: new_gen,
                    verified_bytes: 0,
                    total_exec_bytes: att.total_exec_bytes,
                    detail: Some(truncate_attestation_detail(format!(
                        "live patch revision {} applied over session image",
                        target_rev_id.short()
                    ))),
                };
            }
            let next_rev_bytes = (!target_rev_id.is_base()).then_some(*target_rev_id.as_bytes());
            let prev_rev_id = self.active_revision;
            let cursor = match self
                .journal
                .apply_revision_scoped(delta, new_gen, next_rev_bytes, &att)
            {
                Ok(c) => c,
                Err(e) => {
                    let _ = self.journal.record_attestation(&att);
                    self.poison(format!("invalid acknowledged transition: {e}"));
                    return Err(SdkError::analysis(e.to_string()));
                }
            };
            self.image = validated.into_admitted();
            self.active_revision = target_rev_id;
            self.active_patches = target_patches.clone();
            if !self.raw_code_mutations_overflow {
                self.raw_code_mutations.clear();
            }
            self.record_revision_event(RevisionRecord {
                requested_revision_id: target_rev_id,
                previous_revision_id: prev_rev_id,
                from_observed,
                status: RevisionRecordStatus::Applied,
                changed_bytes: Some(total_changed),
                runs: Some(run_count),
                applied_runs: None,
                mismatch_location: None,
                error: None,
            });
            let final_att = self.journal.attestation();
            Ok(MutationOutcome::Applied {
                revision_id: target_rev_id,
                previous_revision_id: prev_rev_id,
                from_observed,
                changed_bytes: total_changed,
                runs: run_count,
                branch: cursor.branch,
                sequence: cursor.sequence,
                evidence_level: final_att.evidence_level,
                code_generation: final_att.code_generation,
            })
        }
    }

    /// Select a clipped lineage from the session journal and propose untrusted
    /// indirect-dispatch observations bound to `&mut self`.
    ///
    /// Borrowing `&mut self` prevents executing [`Self::step`], [`Self::run`],
    /// or `apply_revision` while the returned [`UntrustedProposal<'_>`] is alive.
    /// Once code generation leaves [`CodeGeneration::INITIAL`], observation
    /// extraction permanently fails with [`EvidenceError::CodeGenerationMutated`],
    /// even after byte-for-byte revert.
    pub fn observations(
        &mut self,
        sel: SelectionRequest,
    ) -> std::result::Result<UntrustedProposal<'_>, EvidenceError> {
        #[cfg(unix)]
        if self.process.is_some()
            && self.drain(None).is_err()
        {
            let att = self.journal.attestation();
            let code_gen = att.code_generation;
            if !code_gen.is_initial() {
                return Err(EvidenceError::CodeGenerationMutated(code_gen));
            }
            if self.diverged_or_mutated_code || att.evidence_level == EvidenceLevel::Diverged {
                return Err(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged));
            }
            return Err(EvidenceError::UnverifiedEvidence(EvidenceLevel::Unverified));
        }
        let att = self.journal.attestation();
        let code_gen = att.code_generation;
        if !code_gen.is_initial() {
            return Err(EvidenceError::CodeGenerationMutated(code_gen));
        }
        if B::NAME == Gdb::NAME
            && let Some((snap_id, _)) = &sel.seed
        {
            match self.snapshot_threads.get(&snap_id.get()) {
                Some((Some(_), snap_epoch))
                    if self.active_thread.is_some() && *snap_epoch == self.thread_epoch => {}
                _ => return Err(EvidenceError::IneligibleSeed),
            }
        }
        let diverged =
            self.diverged_or_mutated_code || att.evidence_level == EvidenceLevel::Diverged;
        if !self.active_revision.is_base()
            && self
                .image
                .mapping()
                .coordinates()
                .rva_to_static(arch_common::Rva(0))
                .is_none_or(|a| a.get() != self.journal.contract().placement.static_base)
        {
            return Err(EvidenceError::ImageMismatch);
        }
        let selection = select(&self.journal, sel)?;
        let attr_image = self.evidence_image.as_ref().unwrap_or(&self.image);
        let result = propose_attributed(selection, attr_image);
        match result {
            Ok(_)
            | Err(EvidenceError::MutatedLineage)
            | Err(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
                if !code_gen.is_initial() =>
            {
                Err(EvidenceError::CodeGenerationMutated(code_gen))
            }
            Ok(_) if diverged => Err(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged)),
            other => other,
        }
    }

    /// Close the session cleanly, shutting down and reaping the adapter child.
    pub fn close(mut self) -> CloseOutcome {
        #[cfg(unix)]
        if let Some(proc) = self.process.take() {
            let reap = proc.close_and_reap_report();
            let err = if reap.reaped && reap.clean_exit {
                None
            } else {
                reap.stderr_tail
                    .or_else(|| Some("adapter exited abnormally during close/detach".into()))
            };
            return CloseOutcome {
                reaped: reap.reaped,
                detach_ok: reap.clean_exit && reap.reaped,
                cleanup_error: err,
            };
        }
        self.cleanup_result.take().unwrap_or(CloseOutcome {
            reaped: true,
            detach_ok: true,
            cleanup_error: None,
        })
    }
}

fn make_diverged_attestation(
    base: &AttestationReport,
    code_generation: CodeGeneration,
    detail: String,
) -> AttestationReport {
    AttestationReport {
        evidence_level: EvidenceLevel::Diverged,
        code_generation,
        verified_bytes: 0,
        total_exec_bytes: base.total_exec_bytes,
        detail: Some(truncate_attestation_detail(detail)),
    }
}

impl<T: Target, B: LiveBackend> Drop for Session<T, B> {
    fn drop(&mut self) {
        #[cfg(unix)]
        if self.process.is_some() {
            self.terminate("session dropped".into());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::target::Elf64;
    use ir_protocol::ImageDigest;

    const HOST_ELF: &[u8] = include_bytes!("../../../../tests/fixtures/link/host.elf");

    fn synthetic_session() -> Session<Elf64, Gdb> {
        let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
        let base_copy = admit_program_copy(&program, None).expect("base copy");
        let eff_copy = admit_program_copy(&program, None).expect("eff copy");
        let contract = ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: program.digest().parse::<ImageDigest>().expect("sha1"),
            placement: Placement {
                static_base: base_copy.load_base(),
                runtime_base: base_copy.load_base(),
                mapping_spans: crate::live::linux::parse_elf64_load_spans(HOST_ELF)
                    .expect("phdrs")
                    .mapping_spans
                    .into_iter()
                    .map(|s| AddrSpan {
                        start: s.start + base_copy.load_base(),
                        len: s.len,
                    })
                    .collect(),
            },
        };
        let verified = AttestationReport::verified_interval(64);
        let sid = next_default_session_id().expect("sid");
        let owner_id = next_session_owner().expect("owner");
        let journal = EventJournal::new_with_attestation(
            SessionId::new(sid).expect("sid"),
            contract,
            Vec::new(),
            verified,
        )
        .expect("journal");
        Session {
            #[cfg(unix)]
            process: None,
            #[cfg(not(unix))]
            _no_unix: (),
            owner_id,
            op_timeout: Duration::from_secs(1),
            terminal_reason: None,
            base_image: base_copy,
            image: eff_copy,
            evidence_image: None,
            active_revision: RevisionId::BASE,
            active_patches: PatchSet::empty(),
            checkpoint_revisions: BTreeMap::new(),
            next_checkpoint_token: 1,
            live_checkpoints: BTreeMap::new(),
            mappings: crate::live::MappingJournal::new(Elf64::MACHINE, journal.cursor()),
            journal,
            last_observation_epoch: Epoch(0),
            retained: 0,
            probes: BTreeMap::new(),
            active_thread: None,
            thread_epoch: 0,
            snapshot_threads: BTreeMap::new(),
            diverged_or_mutated_code: false,
            cleanup_result: None,
            revision_history: VecDeque::new(),
            raw_code_mutations: Vec::new(),
            raw_code_mutations_overflow: false,
            #[cfg(feature = "live")]
            mgba_scope: None,
            _target: PhantomData,
            _backend: PhantomData,
        }
    }

    fn hit_event(addr: u64) -> RuntimeEvent {
        RuntimeEvent {
            epoch: Epoch(0),
            probe_id: ProbeId(1),
            payload: EventPayload::Hit {
                coord: Coord { context: 0, addr },
                regs: BTreeMap::new(),
            },
        }
    }

    fn build_minimal_pe64(preferred_base: u64) -> Vec<u8> {
        let file_align = 0x200usize;
        let sec_align = 0x1000u32;
        let nt = 0x80usize;
        let coff = nt + 4;
        let opt = coff + 20;
        let opt_size = 0xf0usize;
        let sec_table = opt + opt_size;
        let header_len = (sec_table + 2 * 40).div_ceil(file_align) * file_align;
        let mut pe = vec![0u8; header_len + 2 * file_align];
        pe[0..2].copy_from_slice(b"MZ");
        pe[0x3c..0x40].copy_from_slice(&(nt as u32).to_le_bytes());
        pe[nt..nt + 4].copy_from_slice(b"PE\0\0");
        pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes()); // AMD64
        pe[coff + 2..coff + 4].copy_from_slice(&2u16.to_le_bytes()); // .text + .reloc
        pe[coff + 16..coff + 18].copy_from_slice(&(opt_size as u16).to_le_bytes());
        pe[coff + 18..coff + 20].copy_from_slice(&0x2022u16.to_le_bytes()); // EXE | LAA | DLL
        pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes()); // PE32+
        pe[opt + 16..opt + 20].copy_from_slice(&0x1000u32.to_le_bytes()); // entry RVA
        pe[opt + 24..opt + 32].copy_from_slice(&preferred_base.to_le_bytes());
        pe[opt + 32..opt + 36].copy_from_slice(&sec_align.to_le_bytes());
        pe[opt + 36..opt + 40].copy_from_slice(&(file_align as u32).to_le_bytes());
        pe[opt + 56..opt + 60].copy_from_slice(&0x3000u32.to_le_bytes()); // SizeOfImage
        pe[opt + 60..opt + 64].copy_from_slice(&(header_len as u32).to_le_bytes());
        pe[opt + 68..opt + 70].copy_from_slice(&3u16.to_le_bytes()); // CONSOLE
        pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
        // Base relocation directory (index 5) with one DIR64 entry at .text+8.
        pe[opt + 112 + 5 * 8..opt + 112 + 5 * 8 + 4].copy_from_slice(&0x2000u32.to_le_bytes());
        pe[opt + 112 + 5 * 8 + 4..opt + 112 + 5 * 8 + 8].copy_from_slice(&12u32.to_le_bytes());
        pe[sec_table..sec_table + 8].copy_from_slice(b".text\0\0\0");
        pe[sec_table + 8..sec_table + 12].copy_from_slice(&0x100u32.to_le_bytes()); // VirtualSize
        pe[sec_table + 12..sec_table + 16].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
        pe[sec_table + 16..sec_table + 20].copy_from_slice(&(file_align as u32).to_le_bytes());
        pe[sec_table + 20..sec_table + 24].copy_from_slice(&(header_len as u32).to_le_bytes());
        pe[sec_table + 36..sec_table + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // RX code
        let reloc_ent = sec_table + 40;
        let reloc_off = header_len + file_align;
        pe[reloc_ent..reloc_ent + 8].copy_from_slice(b".reloc\0\0");
        pe[reloc_ent + 8..reloc_ent + 12].copy_from_slice(&12u32.to_le_bytes());
        pe[reloc_ent + 12..reloc_ent + 16].copy_from_slice(&0x2000u32.to_le_bytes());
        pe[reloc_ent + 16..reloc_ent + 20].copy_from_slice(&(file_align as u32).to_le_bytes());
        pe[reloc_ent + 20..reloc_ent + 24].copy_from_slice(&(reloc_off as u32).to_le_bytes());
        pe[reloc_ent + 36..reloc_ent + 40].copy_from_slice(&0x4200_0040u32.to_le_bytes());
        pe[header_len..header_len + 6].copy_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        pe[header_len + 8..header_len + 16].copy_from_slice(&(preferred_base + 0x1000).to_le_bytes());
        pe[reloc_off..reloc_off + 4].copy_from_slice(&0x1000u32.to_le_bytes());
        pe[reloc_off + 4..reloc_off + 8].copy_from_slice(&12u32.to_le_bytes());
        pe[reloc_off + 8..reloc_off + 10].copy_from_slice(&0xa008u16.to_le_bytes()); // DIR64 @ +8
        pe[reloc_off + 10..reloc_off + 12].copy_from_slice(&0u16.to_le_bytes()); // padding
        pe
    }

    #[test]
    fn observations_rejects_diverged_session_even_with_verified_segment_and_initial_codegen() {
        let mut session = synthetic_session();
        // Append a real non-empty Verified segment on BranchId::FIRST so `saw_evidence == true`.
        session
            .journal
            .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
            .expect("verified segment");
        assert_eq!(session.journal.segments().len(), 1);
        // Verify baseline selects and accepts that verified segment cleanly.
        {
            let baseline = session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .expect("verified baseline");
            assert_eq!(baseline.lineage().segments.len(), 1);
        }

        // Simulate `diff_live` / uncertain mutation marking journal Diverged with code_gen == 0.
        let diverged = make_diverged_attestation(
            session.journal.attestation(),
            CodeGeneration::INITIAL,
            "simulated drift".into(),
        );
        assert_eq!(diverged.evidence_level, EvidenceLevel::Diverged);
        assert_eq!(diverged.verified_bytes, 0);
        session
            .journal
            .record_attestation(&diverged)
            .expect("record diverged");
        session.diverged_or_mutated_code = true;

        assert_eq!(session.code_generation(), CodeGeneration::INITIAL);
        assert_eq!(session.evidence_level(), EvidenceLevel::Diverged);
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
        );

        // Bumping code_generation escalates permanently to CodeGenerationMutated.
        let bumped = make_diverged_attestation(
            session.journal.attestation(),
            CodeGeneration(1),
            "simulated code mutation".into(),
        );
        session
            .journal
            .record_attestation(&bumped)
            .expect("record bumped");
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
        );
    }

    #[test]
    fn observations_rejects_when_only_sticky_diverged_flag_is_set() {
        let mut session = synthetic_session();
        session
            .journal
            .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
            .expect("verified segment");
        assert_eq!(session.journal.segments().len(), 1);
        session.diverged_or_mutated_code = true;
        assert_eq!(
            session.observations(SelectionRequest::default()).err(),
            Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
        );
    }

    #[test]
    fn observations_reports_code_generation_mutated_over_sampled_segment() {
        let mut session = synthetic_session();
        let sampled = AttestationReport {
            evidence_level: EvidenceLevel::Sampled,
            code_generation: CodeGeneration::INITIAL,
            verified_bytes: 32,
            total_exec_bytes: 64,
            detail: None,
        };
        session
            .journal
            .record_attestation(&sampled)
            .expect("record sampled");
        session
            .journal
            .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
            .expect("sampled segment");
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Sampled))
        );

        let mutated = make_diverged_attestation(
            session.journal.attestation(),
            CodeGeneration(1),
            "code mutated after sampled segment".into(),
        );
        session
            .journal
            .record_attestation(&mutated)
            .expect("record mutated");
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
        );
    }

    #[test]
    fn retain_failure_clears_verified_bytes_and_blocks_observations() {
        let mut session = synthetic_session();
        session
            .journal
            .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
            .expect("verified segment");
        assert_eq!(session.journal.attestation().verified_bytes, 64);
        let pre_gap_through = session.journal.cursor().sequence;
        session.retained = MAX_HISTORY_BYTES - 10;
        assert!(session.retain(64, None).is_err());
        assert_eq!(session.evidence_level(), EvidenceLevel::Diverged);
        assert_eq!(session.journal.attestation().verified_bytes, 0);
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    through: Some(pre_gap_through),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
        );
    }

    #[test]
    fn write_regs_rejects_non_register_fields() {
        let mut session = synthetic_session();
        let mut mem_delta = StateDelta::default();
        mem_delta
            .regs
            .insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 0x42));
        mem_delta.mem.push((0x401000, vec![0x90]));
        let mem_err = session
            .write_regs(mem_delta)
            .expect_err("mixed reg+mem write_regs must fail");
        #[cfg(unix)]
        assert!(
            mem_err.to_string().contains("register edits only"),
            "{mem_err}"
        );
        #[cfg(not(unix))]
        assert!(mem_err.to_string().contains("require Unix"), "{mem_err}");

        let mut input_delta = StateDelta::default();
        input_delta
            .regs
            .insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 0x42));
        input_delta.inputs.insert(0, 1);
        let input_err = session
            .write_regs(input_delta)
            .expect_err("mixed reg+inputs write_regs must fail");
        #[cfg(unix)]
        assert!(
            input_err.to_string().contains("register edits only"),
            "{input_err}"
        );
        #[cfg(not(unix))]
        assert!(input_err.to_string().contains("require Unix"), "{input_err}");
    }

    #[test]
    fn pie_evidence_image_binds_at_static_base_zero() {
        let program = Program::<Elf64>::from_elf_bytes_at(
            HOST_ELF.to_vec(),
            PlacementRequest::at(0x400_000),
        )
        .expect("admit PIE host.elf at 0x400000");
        assert_eq!(program.image().load_base(), 0x400_000);
        let contract = crate::live::linux::build_elf_contract(&program).expect("linux contract");
        assert_eq!(contract.placement.static_base, 0);

        let wrong_base_copy = admit_program_copy(&program, None).expect("default copy");
        let placement = crate::live::linux::linux_admit_placement(&program);
        assert_eq!(placement, Some(0));
        let launcher_copy = admit_program_copy(&program, placement).expect("launcher copy");
        assert_eq!(launcher_copy.load_base(), 0);

        let mut session = synthetic_session();
        session.journal = EventJournal::new_with_attestation(
            SessionId::new(1).expect("sid"),
            contract,
            Vec::new(),
            AttestationReport::verified_interval(64),
        )
        .expect("journal");
        session
            .journal
            .append(vec![hit_event(0x1000)], None, Completeness::Complete, None)
            .expect("verified segment");

        session.image = wrong_base_copy;
        assert_eq!(
            session.observations(SelectionRequest::default()).err(),
            Some(EvidenceError::ImageMismatch)
        );

        session.image = launcher_copy;
        assert!(session.observations(SelectionRequest::default()).is_ok());
    }

    #[test]
    fn admit_program_copy_preserves_rebased_pe_load_base() {
        let preferred = 0x1_4000_0000u64;
        let rebased = 0x1_8000_0000u64;
        let pe_bytes = build_minimal_pe64(preferred);
        let program = Program::<crate::target::Pe64>::from_pe_bytes_at(
            pe_bytes,
            PlacementRequest::at(rebased),
        )
        .expect("admit rebased PE");
        assert_eq!(program.image().load_base(), rebased);
        let copied = admit_program_copy(&program, None).expect("copy rebased PE");
        assert_eq!(copied.load_base(), rebased);

        let spec = crate::live::gdb::GdbTargetSpec::from_pe(&program, "rebased.dll".into())
            .expect("canonical preferred-base PE spec");
        assert_eq!(spec.static_base, preferred);
        assert_eq!(program.image().load_base(), rebased);
        crate::live::gdb::validate_gdb_spec_for_program(&program, &spec)
            .expect("canonical PE spec must validate against rebased program");
    }

    #[test]
    fn make_diverged_attestation_clears_verified_bytes_and_merges_conservatively() {
        let mut session = synthetic_session();
        assert_eq!(session.journal.attestation().verified_bytes, 64);
        let div = make_diverged_attestation(
            session.journal.attestation(),
            CodeGeneration::INITIAL,
            "uncertain apply_revision".into(),
        );
        session
            .journal
            .record_attestation(&div)
            .expect("record diverged");
        let after = session.journal.attestation();
        assert_eq!(after.evidence_level, EvidenceLevel::Diverged);
        assert_eq!(after.verified_bytes, 0);
        assert_eq!(after.code_generation, CodeGeneration::INITIAL);
    }

    #[test]
    fn default_sessions_have_distinct_ids_and_owners() {
        let a = synthetic_session();
        let b = synthetic_session();
        assert_ne!(a.journal.cursor().session, b.journal.cursor().session);
        assert_ne!(a.owner_id, b.owner_id);
    }

    #[test]
    fn checkpoint_owner_and_release_checks_reject_before_rpc() {
        let mut a = synthetic_session();
        let mut b = synthetic_session();
        let ck_raw = CheckpointId(1);
        a.journal.checkpoint(ck_raw).expect("journal ck a");
        b.journal.checkpoint(ck_raw).expect("journal ck b");
        let ck_a = a.record_checkpoint_handle(ck_raw).expect("record ck a");
        let ck_b = b.record_checkpoint_handle(ck_raw).expect("record ck b");

        // Cross-session restore and release must fail on owner mismatch before touching process.
        let restore_err = b.restore(&ck_a).expect_err("foreign checkpoint restore must fail");
        assert!(
            restore_err.to_string().contains("different runtime session"),
            "{restore_err}"
        );
        let release_err = b
            .release_checkpoint(&ck_a)
            .expect_err("foreign checkpoint release must fail");
        assert!(
            release_err.to_string().contains("different runtime session"),
            "{release_err}"
        );

        // Self-validation accepts ck_a while present; once released and even if
        // the backend reuses CheckpointId(1), the old handle remains rejected.
        assert_eq!(a.validate_checkpoint(&ck_a).expect("valid ck_a"), None);
        assert_eq!(b.validate_checkpoint(&ck_b).expect("valid ck_b"), None);
        a.journal.release(ck_raw).expect("release journal ck_a");
        a.live_checkpoints.remove(&ck_raw.0);
        a.checkpoint_revisions.remove(&ck_raw.0);
        assert!(a.validate_checkpoint(&ck_a).is_err());

        a.journal.checkpoint(ck_raw).expect("re-capture reused id 1");
        let ck_a_new = a.record_checkpoint_handle(ck_raw).expect("record reused id 1");
        assert!(
            a.validate_checkpoint(&ck_a).is_err(),
            "stale handle must stay rejected after backend reuses CheckpointId(1)"
        );
        assert_eq!(a.validate_checkpoint(&ck_a_new).expect("new handle valid"), None);
    }

    #[test]
    fn stage_checkpoint_image_and_failed_restore_preserve_state_and_monotonic_gen() {
        let preferred = 0x1_4000_0000u64;
        let pe_bytes = build_minimal_pe64(preferred);
        let program = Program::<crate::target::Pe64>::from_pe_bytes(pe_bytes)
            .expect("admit minimal PE64");
        let exec_pc = preferred + 0x1000;
        let orig = 0xb8u8;
        let ps1 = PatchSet::from_edits(vec![
            ir_image::PatchEdit::new(exec_pc, vec![orig], vec![orig ^ 1], Some("p1".into()))
                .expect("e1"),
        ])
        .expect("ps1");
        let ps2 = PatchSet::from_edits(vec![
            ir_image::PatchEdit::new(exec_pc, vec![orig], vec![orig ^ 2], Some("p2".into()))
                .expect("e2"),
        ])
        .expect("ps2");
        let rev1 = program.apply_patch(ps1.clone()).expect("rev1");
        let rev2 = program.apply_patch(ps2.clone()).expect("rev2");

        let mut s = synthetic_session();
        s.base_image = admit_program_copy(&program, None).expect("base pe");
        s.image = admit_program_copy(&program, None).expect("eff pe");
        let ck_base_id = CheckpointId(10);
        let ck_rev1_id = CheckpointId(11);
        let ck_rev2_id = CheckpointId(12);
        s.journal.checkpoint(ck_base_id).expect("ck base");
        let ck_base = s.record_checkpoint_handle(ck_base_id).expect("record ck base");

        // Advance active state to rev1 and record ck_rev1.
        let r1_img = s.base_image.with_patch_set(ps1.clone()).expect("apply p1");
        let r1_id = r1_img.revision_id();
        assert_eq!(r1_id.short(), rev1.revision_id().short());
        s.image = r1_img.into_admitted();
        s.active_revision = r1_id;
        s.active_patches = ps1.clone();
        s.journal
            .apply_scoped(
                StateDelta::default(),
                MutationScope::Code {
                    new_generation: CodeGeneration(1),
                },
                &make_diverged_attestation(
                    s.journal.attestation(),
                    CodeGeneration(1),
                    "apply rev1".into(),
                ),
            )
            .expect("journal rev1");
        s.journal.checkpoint(ck_rev1_id).expect("ck rev1");
        s.checkpoint_revisions
            .insert(ck_rev1_id.0, (r1_id, ps1.clone()));
        s.journal
            .append(vec![hit_event(exec_pc)], None, Completeness::Complete, None)
            .expect("segment after rev1");

        // Stage rev1 -> base and verify rebuilt effective digest matches base digest.
        let (rebuilt_base, base_rev, base_patches) = s
            .stage_checkpoint_image(&ck_base, None)
            .expect("stage base")
            .expect("differs from rev1");
        assert_eq!(base_rev, RevisionId::BASE);
        assert!(base_patches.is_empty());
        assert_eq!(rebuilt_base.digest(), s.base_image.digest());

        // Stage rev1 -> rev2 (revision-to-revision) rejects journal/saved revision mismatch.
        s.journal.checkpoint(ck_rev2_id).expect("ck rev2");
        let ck_rev2 = s.record_checkpoint_handle(ck_rev2_id).expect("record ck rev2");
        s.checkpoint_revisions
            .insert(ck_rev2_id.0, (rev2.revision_id(), ps2.clone()));
        let mismatched = s.stage_checkpoint_image(&ck_rev2, Some(*r1_id.as_bytes()));
        assert!(mismatched.is_err(), "journal/saved revision mismatch must fail");

        // With matching journal revision metadata, stage succeeds and matches rev2 digest.
        let mut s2 = synthetic_session();
        s2.base_image = admit_program_copy(&program, None).expect("base pe s2");
        s2.image = s2.base_image.with_patch_set(ps1.clone()).expect("p1").into_admitted();
        s2.active_revision = r1_id;
        s2.active_patches = ps1.clone();
        let rev2_att = make_diverged_attestation(
            s2.journal.attestation(),
            CodeGeneration(1),
            "apply rev2".into(),
        );
        s2.journal
            .apply_revision_scoped(
                StateDelta::default(),
                CodeGeneration(1),
                Some(*rev2.revision_id().as_bytes()),
                &rev2_att,
            )
            .expect("journal rev2");
        s2.journal.checkpoint(ck_rev2_id).expect("ck rev2 s2");
        let ck_rev2_s2 = s2
            .record_checkpoint_handle(ck_rev2_id)
            .expect("record ck rev2 s2");
        s2.checkpoint_revisions
            .insert(ck_rev2_id.0, (rev2.revision_id(), ps2.clone()));
        let (rebuilt_rev2, r2_id, _) = s2
            .stage_checkpoint_image(&ck_rev2_s2, Some(*rev2.revision_id().as_bytes()))
            .expect("stage rev2")
            .expect("differs from rev1");
        assert_eq!(r2_id, rev2.revision_id());
        assert_eq!(rebuilt_rev2.digest(), rev2.effective_digest());

        // Failed restore (no live process) leaves active image/revision/patches untouched.
        let before_digest = s.image.digest().to_owned();
        let before_rev = s.active_revision;
        assert!(s.restore(&ck_base).is_err());
        assert_eq!(s.image.digest(), before_digest);
        assert_eq!(s.active_revision, before_rev);
        assert_eq!(s.active_patches, ps1);

        // Journal restore keeps code_generation monotonic so observations stay refused.
        s.journal.restore(ck_base_id).expect("restore journal to base");
        assert_eq!(s.journal.attestation().code_generation, CodeGeneration(1));
        assert_eq!(
            s.observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .err(),
            Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
        );
    }

    #[cfg(unix)]
    #[test]
    fn capture_code_negotiates_and_detaches_without_promoting_live_authority() {
        use std::{os::unix::net::UnixStream, thread};
        use ir_protocol::{
            CapturedSpan, CodeRange, CodeSnapshotCapture, CodeSnapshotRequest, CodeSpanKind,
            CoverageBitmap, CoverageHit, CoverageKind, CoverageWindow, IrpbVersion, Mapping,
            MappingBatch, MappingChange, MappingEvent, MappingPermissions, SharingEvidence,
            transport::{ServerLimits, serve_observable},
        };

        const TEXT: Mapping = Mapping {
            span: AddrSpan { start: 0x500000, len: 2 },
            backing_incarnation_id: 128,
            backing_offset: 64,
            permissions: MappingPermissions::RX,
            sharing_evidence: SharingEvidence::Anonymous,
        };
        const DATA: Mapping = Mapping {
            span: AddrSpan { start: 0x510000, len: 3 },
            backing_incarnation_id: 129,
            backing_offset: 0,
            permissions: MappingPermissions::R,
            sharing_evidence: SharingEvidence::SharedBacking { backing_id: 75 },
        };
        const WINDOW: CoverageWindow = CoverageWindow { first_frame: 70, frame_count: 40 };

        struct Peer {
            contract: ImageContract,
            version: IrpbVersion,
            coverage: CoverageKind,
            drained: bool,
        }

        impl ObservableMachine for Peer {
            fn contract(&self) -> &ImageContract { &self.contract }
            fn irpb_version(&self) -> IrpbVersion { self.version }
            fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> {
                Err(RuntimeError::InvalidProbe)
            }
            fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> {
                Err(RuntimeError::InvalidProbe)
            }
            fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
                Err(RuntimeError::UnknownProbe(id))
            }
            fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> {
                Err(RuntimeError::InvalidProbe)
            }
            fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
                Ok(vec![])
            }
            fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
                assert_eq!(self.coverage, CoverageKind::JournalObserved);
                if self.drained {
                    // Event 3 was missed. No subsequent capture can repair the gap.
                    return Ok(MappingBatch { first_sequence: 4, coverage: self.coverage, events: vec![] });
                }
                self.drained = true;
                Ok(MappingBatch {
                    first_sequence: 1, coverage: self.coverage,
                    events: [TEXT, DATA].into_iter().map(|mapping| MappingEvent {
                        epoch: Epoch(10), change: MappingChange::MappingAdded(mapping),
                    }).collect(),
                })
            }
            fn coverage_bitmap(&mut self, window: CoverageWindow) -> Result<CoverageBitmap, RuntimeError> {
                assert_eq!(window, WINDOW);
                Ok(CoverageBitmap { window, hits: vec![CoverageHit {
                    pc: Coord { context: 0, addr: TEXT.span.start }, count: 125,
                }] })
            }
            fn capture_code(&mut self, request: &CodeSnapshotRequest) -> Result<CodeSnapshotCapture, RuntimeError> {
                assert_eq!(request.spans[0].span, TEXT.span);
                Ok(CodeSnapshotCapture {
                    epoch: Epoch(11), coverage: self.coverage,
                    spans: vec![
                        CapturedSpan { mapping: TEXT, kind: request.spans[0].kind, bytes: vec![0x90, 0xc3] },
                        CapturedSpan { mapping: DATA, kind: request.spans[1].kind, bytes: vec![1, 2, 3] },
                    ],
                })
            }
        }

        let request = CodeSnapshotRequest { spans: vec![
            CodeRange { span: TEXT.span, kind: CodeSpanKind::Executable { context: 0 } },
            CodeRange { span: DATA.span, kind: CodeSpanKind::ReadOnly },
        ] };
        for (version, coverage) in [
            (IrpbVersion::V8, CoverageKind::StopBoundaryOnly),
            (IrpbVersion::V9, CoverageKind::StopBoundaryOnly),
            (IrpbVersion::V9, CoverageKind::JournalObserved),
        ] {
            let mut session = synthetic_session();
            let mut peer = Peer { contract: session.contract().clone(), version, coverage, drained: false };
            let (client, server) = UnixStream::pair().expect("socket pair");
            let task = thread::spawn(move || {
                serve_observable(server.try_clone().expect("server reader"), server, &mut peer, ServerLimits::default())
                    .expect("serve IRPB");
            });
            session.process = Some(AdapterProcess::from_mock_machine(
                client, Instant::now() + Duration::from_secs(5), session.contract(),
            ).expect("negotiate"));
            assert_eq!(session.irpb_version().expect("connected"), version);
            if version == IrpbVersion::V8 {
                let error = session.capture_code(&request).err().expect("unsupported");
                assert!(error.to_string().contains("unsupported by IRPB v8"));
                assert!(session.coverage_bitmap(WINDOW).is_err());
                assert!(session.mapping_journal().is_err());
                assert!(session.is_live());
            } else {
                let at = session.cursor();
                let observed = session.capture_code(&request).expect("capture");
                assert_eq!(observed.cursor(), at);
                assert_eq!(observed.epoch(), Epoch(11));
                assert_eq!(observed.coverage(), coverage);
                assert_eq!(observed.spans()[0].mapping, TEXT);
                assert_eq!(observed.spans()[1].mapping, DATA);
                let detached = observed.into_frozen().expect("detach");
                let record = detached.origin().capture().expect("retained capture");
                assert_eq!(record.cursor, at);
                assert_eq!(record.coverage, coverage);
                assert_eq!(record.mapping, TEXT);
                assert_eq!(record.bundle_key, detached.key());
                assert_eq!(record.window_key, detached.snapshot().key());
                assert_eq!(detached.spans()[1].mapping, Some(DATA));
                assert_eq!(&*detached.spans()[1].bytes, &[1, 2, 3]);
                let lift = detached.entry_function().expect("entry").lift().expect("lift observed code");
                assert_eq!(lift.origin().capture(), Some(record));
                assert!(lift.snapshot().readonly_spans().is_empty());
                assert_eq!(session.coverage_bitmap(WINDOW).expect("window").hits[0].count, 125);
                let later = session.capture_code(&request).expect("recapture after lost mapping");
                assert_eq!(later.coverage(), CoverageKind::StopBoundaryOnly);
                let later = later.into_frozen().expect("detach downgraded");
                assert_eq!(later.origin().capture().expect("capture").coverage, CoverageKind::StopBoundaryOnly);
                assert_eq!(later.key(), detached.key(), "observation counters do not belong in content keys");
            }
            assert!(session.close().detach_ok);
            task.join().expect("server joined");
        }
    }

    #[cfg(unix)]
    #[test]
    fn mapping_drains_isolate_forks_and_reject_stale_stop_only_captures() {
        use std::{os::unix::net::UnixStream, thread};
        use ir_protocol::{
            CapturedSpan, CodeRange, CodeSnapshotCapture, CodeSnapshotRequest, CodeSpanKind,
            CoverageKind, DirtyRegion, IrpbVersion, Mapping, MappingBatch, MappingChange,
            MappingEvent, MappingPermissions, SharingEvidence,
            transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, serve},
        };

        const SPAN: AddrSpan = AddrSpan { start: 0x500000, len: 1 };
        struct Peer {
            contract: ImageContract,
            pending: Vec<MappingEvent>,
            next_sequence: u64,
        }
        impl Peer {
            fn dirty(&mut self) -> u64 {
                let seq = self.next_sequence + self.pending.len() as u64;
                self.pending.push(MappingEvent {
                    epoch: Epoch(seq),
                    change: MappingChange::DirtyRegion(DirtyRegion {
                        address_space: 0, span: SPAN, backing_incarnation_id: None,
                    }),
                });
                seq
            }
        }
        impl ObservableMachine for Peer {
            fn contract(&self) -> &ImageContract { &self.contract }
            fn irpb_version(&self) -> IrpbVersion { IrpbVersion::V9 }
            fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> { panic!("unexpected snapshot") }
            fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> { panic!("unexpected install") }
            fn remove(&mut self, _: ProbeId) -> Result<(), RuntimeError> { panic!("unexpected remove") }
            fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> { panic!("unexpected run") }
            fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { Ok(vec![]) }
            fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
                let first_sequence = self.next_sequence;
                let events = std::mem::take(&mut self.pending);
                self.next_sequence += events.len() as u64;
                Ok(MappingBatch { first_sequence, coverage: CoverageKind::JournalObserved, events })
            }
            fn capture_code(&mut self, request: &CodeSnapshotRequest) -> Result<CodeSnapshotCapture, RuntimeError> {
                Ok(CodeSnapshotCapture {
                    epoch: Epoch(5), coverage: CoverageKind::StopBoundaryOnly,
                    spans: vec![CapturedSpan {
                        mapping: Mapping {
                            span: SPAN, backing_incarnation_id: 1, backing_offset: 0,
                            permissions: MappingPermissions::RX, sharing_evidence: SharingEvidence::Anonymous,
                        },
                        kind: request.spans[0].kind, bytes: vec![0xc3],
                    }],
                })
            }
        }
        impl ReversibleMachine for Peer {
            fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
                // A notification queued just after saving, still on the old branch.
                Ok(CheckpointId(self.dirty()))
            }
            fn restore(&mut self, _: CheckpointId) -> Result<(), RuntimeError> {
                self.dirty();
                Ok(())
            }
            fn release_checkpoint(&mut self, _: CheckpointId) -> Result<(), RuntimeError> { Ok(()) }
        }
        impl MutableMachine for Peer {
            fn apply(&mut self, _: &StateDelta) -> Result<(), RuntimeError> {
                self.dirty();
                Ok(())
            }
        }

        let mut session = synthetic_session();
        let mut peer = Peer { contract: session.contract().clone(), pending: vec![], next_sequence: 1 };
        let (client, server) = UnixStream::pair().expect("socket pair");
        let task = thread::spawn(move || {
            let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
            serve(server.try_clone().expect("reader"), server, &mut peer, caps).expect("serve IRPB");
        });
        session.process = Some(AdapterProcess::from_mock_machine(
            client, Instant::now() + Duration::from_secs(5), session.contract(),
        ).expect("negotiate"));

        // No mapping query precedes the first restore. Odd epochs belong to
        // the branch being left; even epochs are emitted by the transition.
        for epoch in [2, 4, 6] {
            let old = session.cursor().branch;
            let ck = session.checkpoint().expect("checkpoint");
            if epoch == 2 {
                session.restore(&ck).expect("restore");
            } else if epoch == 4 {
                session.write_memory(SPAN.start, vec![1]).expect("memory write");
            } else {
                let mut delta = StateDelta::default();
                delta.regs.insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 42));
                session.write_regs(delta).expect("register write");
            }
            let at = session.cursor();
            assert_ne!(at.branch, old);
            let journal = session.mapping_journal().expect("first mapping drain on new branch");
            assert_eq!(journal.cursor(), at);
            assert_eq!(journal.next_sequence(), epoch + 1);
            assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
            assert_eq!(journal.dirty_regions().map(|(e, _)| e).collect::<Vec<_>>(), [Epoch(epoch)]);
        }
        let request = CodeSnapshotRequest {
            spans: vec![CodeRange { span: SPAN, kind: CodeSpanKind::Executable { context: 0 } }],
        };
        let error = session.capture_code(&request).err().expect("capture predates latest mapping event");
        assert!(error.to_string().contains("stale code capture epoch"));
        assert!(!session.is_live());
        task.join().expect("server joined");
    }

    #[cfg(unix)]
    #[test]
    fn mock_rpc_checkpoint_apply_revision_and_restore_round_trip() {
        checkpoint_revision_round_trip(ir_protocol::IrpbVersion::V8);
    }

    #[cfg(unix)]
    #[test]
    fn v9_revision_and_restore_exclude_preflight_and_legacy_drain_notifications() {
        checkpoint_revision_round_trip(ir_protocol::IrpbVersion::V9);
    }

    #[cfg(unix)]
    fn checkpoint_revision_round_trip(version: ir_protocol::IrpbVersion) {
        use std::io::{BufReader, BufWriter};
        use std::os::unix::net::UnixStream;
        use std::sync::{Arc, Mutex};
        use std::thread;

        use ir_protocol::{
            CoverageKind, DirtyRegion, IrpbVersion, MappingBatch, MappingChange, MappingEvent,
            transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, serve},
        };

        // Distinct region tags identify the RPC that queued each notification.
        const SNAPSHOT: u32 = 1;
        const LEGACY_DRAIN: u32 = 2;
        const APPLY: u32 = 3;
        const RESTORE: u32 = 4;

        struct MockReversibleMachine {
            version: IrpbVersion,
            pending: MappingBatch,
            drains_since_snapshot: usize,
            contract: ImageContract,
            attestation: AttestationReport,
            entry_pc: u64,
            mem: BTreeMap<u64, u8>,
            checkpoints: BTreeMap<u64, (BTreeMap<u64, u8>, AttestationReport)>,
            next_ck: u64,
            restored: Arc<Mutex<Vec<u64>>>,
        }

        impl MockReversibleMachine {
            fn notify(&mut self, address_space: u32) {
                if self.version == IrpbVersion::V9 {
                    self.pending.events.push(MappingEvent {
                        epoch: Epoch(1),
                        change: MappingChange::DirtyRegion(DirtyRegion {
                            address_space, span: AddrSpan { start: 0, len: 1 }, backing_incarnation_id: None,
                        }),
                    });
                }
            }
        }

        impl ObservableMachine for MockReversibleMachine {
            fn contract(&self) -> &ImageContract { &self.contract }
            fn irpb_version(&self) -> IrpbVersion { self.version }
            fn attestation(&self) -> AttestationReport { self.attestation.clone() }
            fn snapshot(&mut self, query: &StateQuery) -> std::result::Result<PartialState, RuntimeError> {
                self.drains_since_snapshot = 0;
                self.notify(SNAPSHOT);
                let mut mem = ir_protocol::MemoryMap::default();
                for q in &query.mem_spans {
                    match q {
                        MemSpanQuery::Absolute(span) => {
                            let bytes: Vec<u8> = (span.start..span.start + span.len)
                                .map(|a| self.mem.get(&a).copied().unwrap_or(0))
                                .collect();
                            mem.insert(span.start, bytes, true)?;
                        }
                        MemSpanQuery::RegRelative { .. } | MemSpanQuery::PointerChase { .. } => {}
                    }
                }
                Ok(PartialState {
                    location: TargetAddr::Module(Coord { context: 0, addr: self.entry_pc }),
                    chase_ends: Vec::new(),
                    epoch: Epoch(1),
                    regs: BTreeMap::new(),
                    mem,
                })
            }
            fn install(&mut self, _spec: ProbeSpec) -> std::result::Result<ProbeId, RuntimeError> {
                Ok(ProbeId(1))
            }
            fn remove(&mut self, _id: ProbeId) -> std::result::Result<(), RuntimeError> { Ok(()) }
            fn run(&mut self, _until: RunUntil) -> std::result::Result<StopReport, RuntimeError> {
                Ok(StopReport {
                    location: TargetAddr::Module(Coord { context: 0, addr: self.entry_pc }),
                    epoch: Epoch(1),
                    reason: StopReason::StepLimit,
                    steps: 0,
                    events_truncated: false,
                })
            }
            fn drain_events(&mut self) -> std::result::Result<Vec<RuntimeEvent>, RuntimeError> {
                self.drains_since_snapshot += 1;
                self.notify(LEGACY_DRAIN);
                Ok(Vec::new())
            }
            fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
                let events = std::mem::take(&mut self.pending.events);
                let first_sequence = self.pending.first_sequence;
                self.pending.first_sequence += events.len() as u64;
                Ok(MappingBatch { first_sequence, coverage: self.pending.coverage, events })
            }
        }

        impl MutableMachine for MockReversibleMachine {
            fn apply(&mut self, delta: &StateDelta) -> std::result::Result<(), RuntimeError> {
                self.notify(APPLY);
                for (addr, bytes) in &delta.mem {
                    for (off, &b) in bytes.iter().enumerate() {
                        self.mem.insert(*addr + off as u64, b);
                    }
                }
                if !delta.mem.is_empty() {
                    let next_gen = CodeGeneration(self.attestation.code_generation.0 + 1);
                    self.attestation = make_diverged_attestation(
                        &self.attestation,
                        next_gen,
                        "mock patch applied".into(),
                    );
                }
                Ok(())
            }
        }

        impl ReversibleMachine for MockReversibleMachine {
            fn checkpoint(&mut self) -> std::result::Result<CheckpointId, RuntimeError> {
                let id = self.next_ck;
                self.next_ck += 1;
                self.checkpoints
                    .insert(id, (self.mem.clone(), self.attestation.clone()));
                Ok(CheckpointId(id))
            }
            fn restore(&mut self, id: CheckpointId) -> std::result::Result<(), RuntimeError> {
                if self.version == IrpbVersion::V8 {
                    assert_eq!(self.drains_since_snapshot, 2, "v8 SDK and transport both drain before restore");
                }
                self.notify(RESTORE);
                let (mem, att) = self
                    .checkpoints
                    .get(&id.0)
                    .cloned()
                    .ok_or_else(|| RuntimeError::Trace(format!("missing ck {}", id.0)))?;
                self.mem = mem;
                self.attestation = att;
                self.restored.lock().expect("lock").push(id.0);
                Ok(())
            }
            fn release_checkpoint(&mut self, id: CheckpointId) -> std::result::Result<(), RuntimeError> {
                self.checkpoints.remove(&id.0);
                Ok(())
            }
        }

        let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
        let base_digest = program.digest().to_owned();
        let entry_pc = match program.image().bytes() {
            ImageBytes::Elf(e) => e.entry.pc,
            ImageBytes::Pe(_) | ImageBytes::N64(_) | ImageBytes::Gba { .. } => {
                panic!("expected ELF")
            }
        };
        let orig_byte = program
            .image()
            .locate(entry_pc)
            .expect("entry byte")
            .1
            .bytes[0];
        let repl_byte = if orig_byte == 0x90 { 0xc3 } else { 0x90 };
        let patches = PatchSet::from_edits(vec![
            ir_image::PatchEdit::new(entry_pc, vec![orig_byte], vec![repl_byte], Some("mock".into()))
                .expect("edit"),
        ])
        .expect("patchset");
        let revision = program.apply_patch(patches.clone()).expect("apply patch");

        let mut session = synthetic_session();
        let contract = session.journal.contract().clone();
        let mut initial_mem = BTreeMap::new();
        for (start, bytes) in base_exec_slices(program.image()) {
            for (off, &b) in bytes.iter().enumerate() {
                initial_mem.insert(start + off as u64, b);
            }
        }
        let restored = Arc::new(Mutex::new(Vec::new()));
        let restored_srv = Arc::clone(&restored);
        let (client_stream, server_stream) = UnixStream::pair().expect("socket pair");
        let srv_att = AttestationReport::verified_interval(64);
        let server_thread = thread::spawn(move || {
            let mut machine = MockReversibleMachine {
                version,
                pending: MappingBatch { first_sequence: 1, coverage: CoverageKind::JournalObserved, events: vec![] },
                drains_since_snapshot: 0,
                contract,
                attestation: srv_att,
                entry_pc,
                mem: initial_mem,
                checkpoints: BTreeMap::new(),
                next_ck: 1,
                restored: restored_srv,
            };
            let reader = BufReader::new(server_stream.try_clone().expect("clone server"));
            let writer = BufWriter::new(server_stream);
            let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
            let _ = serve(reader, writer, &mut machine, caps);
        });

        let expected = session.journal.contract().clone();
        let deadline = Instant::now() + Duration::from_secs(5);
        session.process = Some(
            AdapterProcess::from_mock_machine(client_stream, deadline, &expected)
                .expect("connect mock RPC"),
        );

        let ck = session.checkpoint().expect("mock checkpoint");
        // Seed a verified event before patch mutation so we confirm permanent refusal after restore.
        session
            .journal
            .append(vec![hit_event(entry_pc)], None, Completeness::Complete, None)
            .expect("verified segment");
        let base_branch = session.cursor().branch;
        let check_branch = |session: &mut Session<Elf64, Gdb>, expected: &[u32]| {
            let at = session.cursor();
            let mappings = session.mapping_journal().expect("drain new branch");
            assert_eq!(mappings.cursor(), at);
            assert_eq!(mappings.coverage(), CoverageKind::JournalObserved);
            assert_eq!(mappings.dirty_regions().map(|(_, d)| d.address_space).collect::<Vec<_>>(), expected);
        };

        // Drive the real public `Session::apply_revision` path end-to-end.
        let mut_outcome = session.apply_revision(&revision).expect("public apply_revision");
        assert!(
            matches!(mut_outcome, MutationOutcome::Applied { .. }),
            "expected Applied apply_revision outcome: {mut_outcome:?}"
        );
        assert_eq!(session.effective_digest(), revision.effective_digest());
        assert_ne!(session.effective_digest(), base_digest);
        if version == IrpbVersion::V9 {
            // The mapping query itself causes the final legacy drain.
            check_branch(&mut session, &[APPLY, LEGACY_DRAIN]);
        }
        let read_byte = |sess: &mut Session<Elf64, Gdb>| -> u8 {
            let snap = sess
                .inspect(StateQuery {
                    regs: Vec::new(),
                    mem_spans: vec![MemSpanQuery::Absolute(
                        AddrSpan::new(entry_pc, 1).expect("1-byte span"),
                    )],
                })
                .expect("inspect entry byte");
            snap.snapshot
                .mem
                .segments()
                .find_map(|(start, seg)| {
                    let off = usize::try_from(entry_pc.checked_sub(start)?).ok()?;
                    seg.bytes.get(off).copied()
                })
                .expect("entry byte present in snapshot")
        };
        assert_eq!(read_byte(&mut session), repl_byte);

        // Restore through mock RPC + journal publication + atomic image rebuild.
        let (restored_branch, _seq) = session.restore(&ck).expect("mock restore");
        assert_ne!(restored_branch, base_branch);
        assert_eq!(*restored.lock().expect("lock"), vec![ck.id.0]);
        if version == IrpbVersion::V9 {
            check_branch(&mut session, &[RESTORE, LEGACY_DRAIN]);
        }
        assert_eq!(session.active_revision(), RevisionId::BASE);
        assert!(session.active_patches().is_empty());
        assert_eq!(session.effective_digest(), base_digest);
        // Confirm backend memory itself was restored over RPC, not just session metadata.
        assert_eq!(read_byte(&mut session), orig_byte);
        // Code generation stays monotonic so prior-branch observations stay refused.
        let code_gen = session.code_generation();
        assert!(code_gen.0 >= 1, "expected mutated code generation >= 1, got {code_gen:?}");
        assert_eq!(
            session
                .observations(SelectionRequest {
                    branch: Some(base_branch),
                    ..SelectionRequest::default()
                })
                .err(),
            Some(EvidenceError::CodeGenerationMutated(code_gen))
        );

        if version == IrpbVersion::V9 {
            // Matching live bytes produce a metadata-only fork after preflight.
            session.write_memory(entry_pc, vec![repl_byte]).expect("raw patch");
            let transition = session.apply_revision_transition(
                revision.revision_id(), &patches, revision.base_digest(), program.image().load_base(),
                Some(RevisionId::BASE), crate::live::TransitionBaseline::ObservedLive,
            ).expect("adopt existing patch");
            assert!(matches!(transition, MutationOutcome::MetadataOnly { .. }));
            check_branch(&mut session, &[LEGACY_DRAIN]);
        }

        drop(session.process.take());
        server_thread.join().expect("join mock server");
    }
}
