use super::*;

impl<T: Target, B: LiveBackend> Session<T, B> {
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
}
