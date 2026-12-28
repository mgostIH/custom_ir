use super::*;

impl<T: Target, B: LiveBackend> Session<T, B> {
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
}
