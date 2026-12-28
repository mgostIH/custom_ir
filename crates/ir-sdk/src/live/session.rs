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

mod checkpoint;
mod control;
mod diff;
mod helpers;
mod memory;
mod patch;
mod revision;
mod state;
mod types;
#[cfg(test)]
mod tests;

#[cfg(unix)]
pub(crate) use helpers::build_session;
pub(crate) use helpers::{admit_program_copy, admit_revision_copy};
pub use helpers::{
    decode_hex, default_context, hex_bytes, is_fatal_transport_error, parse_reg_name, parse_write_regs,
};
pub use patch::{
    active_patch_byte_map, base_exec_slices, compute_patch_transition_runs_with_raw,
    runtime_exec_expected_bytes,
};
pub(crate) use state::{next_default_session_id, next_session_owner};
pub use types::*;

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
