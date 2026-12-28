use super::*;

impl<T: Target, B: LiveBackend> Session<T, B> {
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
}
