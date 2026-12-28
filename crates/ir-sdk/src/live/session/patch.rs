use super::*;

const GBA_ROM_BASE: u64 = 0x0800_0000;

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
