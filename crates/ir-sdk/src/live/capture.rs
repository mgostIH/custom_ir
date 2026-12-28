//! Stop-scoped v9 observations. Mapping history and instruction-hit counts
//! are independent of v8 probe recordings and do not upgrade attestation.

use std::marker::PhantomData;

use ir_protocol::{CodeSnapshotCapture, ObservableMachine, RuntimeError};
use ir_runtime::journal::{Cursor, EventJournal};

use crate::{FrozenCode, Result, SdkError, Target};
use super::session::{LiveBackend, Session, is_fatal_transport_error};

pub use ir_protocol::{
    AddrSpan, CapturedSpan, CodeRange, CodeSnapshotRequest, CodeSpanKind, CoverageBitmap,
    CoverageHit, CoverageKind, CoverageWindow, DirtyRegion, Epoch, IrpbVersion, Mapping,
    MappingBatch, MappingChange, MappingEvent, MappingPermissions, PriorMapping, SharingEvidence,
};
pub use ir_workbench::claim::snapshot::journal::{CoverageDelta, MappingJournal, diff_coverage};

/// One stop, borrowed from the session's current journal. Even a complete
/// journal describes topology only. Backing storage can change through other
/// mappings or devices; instruction publication and coherence are not inferred.
/// Detachment consumes the observation and retains its origin on every window.
///
/// ```compile_fail,E0277
/// use ir_sdk::{Elf64, live::ObservedCode};
/// fn image(code: ObservedCode<'_, Elf64>) -> ir_image::AdmittedImage { code.into() }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::{Elf64, live::ObservedCode};
/// fn prove(code: ObservedCode<'_, Elf64>) -> ir_workbench::claim::ProvedOnMachine { code.into() }
/// ```
/// ```compile_fail,E0499
/// use ir_sdk::{Elf64, live::{CodeSnapshotRequest, Linux, Session}};
/// fn stale(session: &mut Session<Elf64, Linux>, request: &CodeSnapshotRequest) -> ir_sdk::Result<()> {
///     let code = session.capture_code(request)?;
///     session.step()?;
///     let _ = code.into_frozen()?;
///     Ok(())
/// }
/// ```
/// ```compile_fail,E0515
/// use ir_sdk::{Elf64, live::{CodeSnapshotRequest, Linux, ObservedCode, Session}};
/// fn escape(mut session: Session<Elf64, Linux>, request: &CodeSnapshotRequest)
///     -> ir_sdk::Result<ObservedCode<'static, Elf64>> {
///     session.capture_code(request)
/// }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::{Elf64, live::ObservedCode};
/// fn strip(code: ObservedCode<'_, Elf64>) -> Vec<u8> { code.into() }
/// ```
#[must_use = "inspect the stop-scoped observation or detach it with into_frozen"]
pub struct ObservedCode<'a, T: Target> {
    journal: &'a EventJournal,
    capture: CodeSnapshotCapture,
    _target: PhantomData<T>,
}

impl<T: Target> ObservedCode<'_, T> {
    pub fn cursor(&self) -> Cursor { self.journal.cursor() }
    pub fn epoch(&self) -> Epoch { self.capture.epoch }
    pub fn coverage(&self) -> CoverageKind { self.capture.coverage }
    pub fn spans(&self) -> &[CapturedSpan] { &self.capture.spans }

    /// Detach while retaining the observation's provenance. Live ranges may
    /// alias physical bytes; `FrozenCode::checked_spans` rejects such captures.
    pub fn into_frozen(self) -> Result<FrozenCode<T>> {
        FrozenCode::from_capture(self.capture, self.journal.cursor())
    }
}

impl<T: Target, B: LiveBackend> Session<T, B> {
    pub fn irpb_version(&mut self) -> Result<IrpbVersion> {
        #[cfg(unix)]
        { Ok(self.process_mut()?.machine().version()) }
        #[cfg(not(unix))]
        { Err(SdkError::analysis("live runtime sessions require Unix")) }
    }

    fn require_v9(&mut self) -> Result<()> {
        if self.irpb_version()? != IrpbVersion::V9 {
            return Err(SdkError::analysis("unsupported by IRPB v8 adapter; requires IRPB v9"));
        }
        Ok(())
    }

    fn observe_v9<R>(&mut self, rpc: impl FnOnce(&mut dyn ObservableMachine) -> Result<R, RuntimeError>) -> Result<R> {
        #[cfg(not(unix))]
        { let _ = rpc; Err(SdkError::analysis("live runtime sessions require Unix")) }
        #[cfg(unix)]
        {
            rpc(self.process_mut()?.machine()).map_err(|error| {
                if is_fatal_transport_error(&error) {
                    self.poison(format!("IRPB v9 observation failed: {error}"));
                }
                SdkError::analysis(error.to_string())
            })
        }
    }

    /// Pending events precede the mutation/restore itself, so consume both
    /// streams at the old cursor before issuing the branch-changing RPC.
    #[cfg(unix)]
    pub(super) fn drain_before_branch(&mut self) -> Result<()> {
        self.drain(None)?;
        self.cut_mappings_before_branch()
    }

    /// The last RPC before a branch change, including after any preflight reads.
    #[cfg(unix)]
    pub(super) fn cut_mappings_before_branch(&mut self) -> Result<()> {
        if self.irpb_version()? == IrpbVersion::V9 {
            self.update_mappings()?;
        }
        Ok(())
    }

    fn update_mappings(&mut self) -> Result<&mut MappingJournal> {
        let at = self.cursor();
        let invalid = |error| SdkError::analysis(format!("invalid mapping history: {error:?}"));
        if self.mappings.cursor().branch != at.branch {
            self.mappings.begin_branch(at).map_err(invalid)?;
        }
        let batch = self.observe_v9(|machine| machine.drain_mappings()).inspect_err(|_| {
            self.mappings.mark_gap();
        })?;
        let last = batch.events.last().map(|event| event.epoch);
        self.mappings.append(at, batch).map_err(invalid)?;
        if let Some(epoch) = last {
            self.last_observation_epoch = self.last_observation_epoch.max(epoch);
        }
        Ok(&mut self.mappings)
    }

    /// Drain mapping observations through the current stop. The returned
    /// journal belongs to this session and branch only.
    pub fn mapping_journal(&mut self) -> Result<&MappingJournal> {
        self.require_v9()?;
        self.drain(None)?;
        Ok(self.update_mappings()?)
    }

    /// Retrieve a complete window without resuming the target. Use
    /// [`diff_coverage`] to compare idle and input-driven runs.
    pub fn coverage_bitmap(&mut self, window: CoverageWindow) -> Result<CoverageBitmap> {
        self.require_v9()?;
        window.validate().map_err(|e| SdkError::invalid_argument(format!("invalid coverage window: {e:?}")))?;
        self.observe_v9(|machine| machine.coverage_bitmap(window))
    }

    /// Capture exactly the requested executable and read-only runtime ranges.
    /// A journal-observed response must reconcile with the mapping drain;
    /// any missed transition limits the observation to the stop boundary.
    pub fn capture_code(&mut self, request: &CodeSnapshotRequest) -> Result<ObservedCode<'_, T>> {
        self.require_v9()?;
        request.validate(T::MACHINE).map_err(|e| SdkError::invalid_argument(format!("invalid code capture: {e:?}")))?;
        self.drain(None)?;
        let mut capture = self.observe_v9(|machine| machine.capture_code(request))?;
        if capture.coverage == CoverageKind::JournalObserved {
            self.update_mappings()?;
        }
        if capture.epoch < self.last_observation_epoch {
            self.poison("stale code capture epoch".into());
            return Err(SdkError::analysis("stale code capture epoch"));
        }
        self.last_observation_epoch = capture.epoch;
        match capture.coverage {
            CoverageKind::JournalObserved => self.mappings.reconcile(&mut capture),
            CoverageKind::StopBoundaryOnly => self.mappings.mark_gap(),
        }
        Ok(ObservedCode { journal: self.journal(), capture, _target: PhantomData })
    }
}
