use super::*;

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
