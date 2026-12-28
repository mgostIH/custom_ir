use super::*;

impl<T: Target, B: LiveBackend> Session<T, B> {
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
}
