use super::*;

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

impl<T: Target, B: LiveBackend> Drop for Session<T, B> {
    fn drop(&mut self) {
        #[cfg(unix)]
        if self.process.is_some() {
            self.terminate("session dropped".into());
        }
    }
}
