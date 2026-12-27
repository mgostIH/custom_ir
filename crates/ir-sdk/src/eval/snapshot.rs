//! Runtime snapshot capture admission, W^X code checks, and replay execution.

use std::collections::{BTreeMap, BTreeSet};

use ir_core::{
    ast::{Bits, Endian, RegId},
    provenance::Address,
};
use ir_eval::sandbox::{MemoryRegion, SandboxConfig};
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{WorkspaceSession, trace::Snapshot};

use crate::error::{Result, SdkError};

use super::{
    EvalResult, GuestEvalSpec,
    guest::{ANALYST_MEM, Guest, MAX_MAPPED_BYTES, execute_guest_eval},
};

fn validate_regions(regions: &[MemoryRegion]) -> std::result::Result<(), String> {
    let mut prev_end: Option<u64> = None;
    for region in regions {
        let end = region
            .start
            .checked_add(region.bytes.len() as u64)
            .ok_or("memory region range overflows address space")?;
        if let Some(prev) = prev_end
            && region.start < prev
        {
            return Err("memory regions must be sorted and non-overlapping".into());
        }
        prev_end = Some(end);
    }
    Ok(())
}

/// Verify that no writable or modified memory span overlaps executable bytes.
pub fn check_captured_code(
    regions: &[MemoryRegion],
    pc: u64,
    code: &[u8],
    label: &str,
) -> std::result::Result<(), String> {
    validate_regions(regions)?;
    let end = pc
        .checked_add(code.len() as u64)
        .ok_or("executable code range overflows")?;
    let first = regions.partition_point(|r| r.start.saturating_add(r.bytes.len() as u64) <= pc);
    for region in regions[first..].iter().take_while(|r| r.start < end) {
        let region_end = region
            .start
            .checked_add(region.bytes.len() as u64)
            .ok_or("memory region range overflows address space")?;
        let start = region.start.max(pc);
        let stop = region_end.min(end);
        let offset = (start - region.start) as usize;
        let code_offset = (start - pc) as usize;
        let len = (stop - start) as usize;
        if region.writable
            || region.bytes[offset..offset + len] != code[code_offset..code_offset + len]
        {
            let source = if region.name == ANALYST_MEM {
                "--mem"
            } else {
                "snapshot memory"
            };
            return Err(format!(
                "{source} overlaps {label}executable code at {start:#x} with writable or modified bytes"
            ));
        }
    }
    Ok(())
}

/// Reject memory spans overlapping executable sections of `image`.
pub fn check_image_code(
    image: &AdmittedImage,
    regions: &[MemoryRegion],
) -> std::result::Result<(), String> {
    let check = |pc, bytes| check_captured_code(regions, pc, bytes, "");
    match image.bytes() {
        ImageBytes::Elf(image) => {
            for (pc, bytes) in image.executable_bytes() {
                check(pc, bytes)?;
            }
        }
        ImageBytes::Pe(image) => {
            for (pc, bytes) in image.executable_bytes() {
                check(pc, bytes)?;
            }
        }
        ImageBytes::Gba { rom: bytes, .. } => check(gba_image::ROM, bytes)?,
        ImageBytes::N64(_) => {}
    }
    Ok(())
}

/// Validate analyst memory against statically reachable N64 boot code and index ranges.
pub fn check_boot_code(
    image: &ir_image::n64::Image,
    entry: Address,
    index: Option<&mut WorkspaceSession>,
    regions: &[MemoryRegion],
) -> std::result::Result<(), String> {
    let payload = image.kernel_range();
    validate_regions(regions)?;
    let overlap = |start, end| {
        let first =
            regions.partition_point(|r| r.start.saturating_add(r.bytes.len() as u64) <= start);
        regions
            .get(first)
            .filter(|r| r.start < end)
            .map(|r| r.start.max(start))
    };
    if overlap(payload.start, payload.end).is_none() {
        return Ok(());
    }
    let mut pending = vec![image.entry, entry];
    if let Some(index) = index {
        let contract = &index.header().semantic_contract;
        for &(start, end) in &contract.code_ranges {
            if let Some(pc) = overlap(start, end) {
                return Err(format!("--mem overlaps N64 executable code at {pc:#x}"));
            }
        }
        for &(start, end) in &contract.boot_rodata {
            if let Some(pc) = overlap(start, end) {
                return Err(format!("--mem overlaps immutable boot data at {pc:#x}"));
            }
        }
        for row in &index.report_snapshot()?.functions {
            pending.push(row.entry.into());
            pending.extend(
                row.joined()
                    .calls
                    .iter()
                    .map(|edge| Address::from(edge.target)),
            );
            pending.extend(
                row.joined()
                    .indirect_sites
                    .iter()
                    .flatten()
                    .flat_map(|site| site.targets.iter().copied().map(Address::from)),
            );
        }
    }
    let mut visited = vec![false; ((payload.end - payload.start) as usize).div_ceil(4)];
    while let Some(at) = pending.pop() {
        if at.context != image.entry.context
            || !payload.contains(&at.pc)
            || !at.pc.is_multiple_of(4)
        {
            continue;
        }
        if std::mem::replace(&mut visited[((at.pc - payload.start) / 4) as usize], true) {
            continue;
        }
        let unit = image.decode(at, None)?;
        let end = at.pc + unit.as_ref().map_or(4, |u| u.len as u64);
        if let Some(pc) = overlap(at.pc, end) {
            return Err(format!("--mem overlaps N64 executable code at {pc:#x}"));
        }
        let Some(unit) = unit else {
            continue;
        };
        if let Some(call) = unit.exits.direct_call() {
            pending.push(call.target);
        }
        if let Some((_, resume)) = unit.exits.call_site() {
            pending.push(resume);
        }
        let (_, exits) = ir_passes::cfg::window_exits(at, &unit)?;
        pending.extend(exits.into_iter().map(|(_, target)| target));
    }
    Ok(())
}

#[test]
fn boot_overlap_check_rejects_a_reachable_missing_delay_slot() -> std::result::Result<(), String> {
    let mut rom = vec![0u8; 0x1010];
    rom[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // jr ra; nop; data; jr ra (missing delay slot at the end of the payload).
    for offset in [0x1000, 0x100c] {
        rom[offset..offset + 4].copy_from_slice(&0x03e0_0008u32.to_be_bytes());
    }
    let image = ir_image::n64::Image::parse(rom)?;
    let data = MemoryRegion {
        start: image.entry.pc + 8,
        bytes: vec![0; 4],
        writable: true,
        name: ANALYST_MEM.into(),
    };
    check_boot_code(&image, image.entry, None, std::slice::from_ref(&data))?;
    let tail = Address { pc: image.entry.pc + 12, ..image.entry };
    let error = check_boot_code(&image, tail, None, &[data]).expect_err("truncated jump");
    assert!(error.contains("delay slot") && error.contains(&format!("{:#x}", tail.pc)), "{error}");
    Ok(())
}

/// Validate snapshot memory spans for non-empty ranges, checked exclusive ends,
/// sorted order, and non-overlap before any lookup or W^X check.
pub(crate) fn validate_capture_memory(capture: &Snapshot) -> std::result::Result<(), String> {
    let mut prev_end: Option<u64> = None;
    for region in &capture.memory {
        if region.bytes.is_empty() {
            return Err("snapshot memory region bytes cannot be empty".into());
        }
        let end = region
            .addr
            .checked_add(region.bytes.len() as u64)
            .ok_or("snapshot memory range overflows address space")?;
        if let Some(prev) = prev_end
            && region.addr < prev
        {
            return Err("snapshot memory regions must be sorted and non-overlapping".into());
        }
        prev_end = Some(end);
    }
    Ok(())
}

/// Resolve the captured entry PC, honoring GBA `T`-bit overrides (`t` or `$t`).
pub fn resolve_captured_entry(
    guest: &Guest<'_, '_>,
    capture: &Snapshot,
    registers: &BTreeMap<RegId, Bits>,
) -> std::result::Result<Address, String> {
    let raw = if matches!(guest.image.bytes(), ImageBytes::Gba { .. }) {
        let t_reg = arch_common::registers::gba::T;
        let t_bit = registers.get(&t_reg).map(Bits::low_u64).or_else(|| {
            capture
                .regs
                .iter()
                .find(|(k, _)| guest.register(k).is_ok_and(|reg| reg.id == t_reg))
                .and_then(|(_, v)| Bits::parse(ir_core::ast::Width::B1, v).ok())
                .map(|b| b.low_u64())
        });
        t_bit.map_or(capture.entry, |t| (capture.entry & !1) | t)
    } else {
        capture.entry
    };
    guest.captured_pc(raw)
}

/// Populate `cfg` with captured registers, return boundary, and memory spans.
pub fn prepare_capture(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    capture: &Snapshot,
) -> std::result::Result<usize, String> {
    validate_capture_memory(capture)?;
    let mut regs = BTreeSet::new();
    for (name, value) in &capture.regs {
        let reg = guest.register(name)?;
        if !regs.insert(reg.id) {
            return Err(format!(
                "duplicate architectural capture register {}",
                reg.name
            ));
        }
        if Some(reg.id) != cfg.pc_reg {
            cfg.initial_regs
                .insert(reg.id, Bits::parse(reg.width, value)?);
        }
    }
    cfg.captured_return = Some(guest.captured_pc(captured_return(cfg, capture)?)?);
    install_capture(cfg, capture)
}

/// Verify the source image and its placement before selecting a single snapshot.
/// Trace records are observations, not authority to replace loader-owned code.
pub fn evaluate_trace(
    image: &AdmittedImage,
    trace: &ir_index::trace::Trace,
    id: &str,
    spec: GuestEvalSpec,
) -> Result<EvalResult> {
    trace
        .check_image(image.digest())
        .map_err(SdkError::invalid_argument)?;
    let base = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
        gba_image::ROM
    } else {
        image.load_base()
    };
    if trace.image_base != base || trace.module_base != trace.image_base {
        return Err(SdkError::invalid_argument(format!(
            "snapshot runtime base {:#x} does not match guest image base {base:#x}",
            trace.module_base
        )));
    }
    let capture = trace
        .snapshots
        .get(id)
        .ok_or_else(|| SdkError::invalid_argument(format!("unknown trace snapshot id {id:?}")))?;
    evaluate_snapshot(image, capture, spec)
}

/// Replay a captured runtime snapshot against `image` with optional register overrides.
pub fn evaluate_snapshot(
    image: &AdmittedImage,
    capture: &Snapshot,
    mut spec: GuestEvalSpec,
) -> Result<EvalResult> {
    let elf = super::guest::cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    spec.entry =
        resolve_captured_entry(&guest, capture, &spec.registers).map_err(SdkError::target)?;
    execute_guest_eval(image, spec, Some(capture), None, None)
}

fn captured_return(
    cfg: &SandboxConfig,
    capture: &Snapshot,
) -> std::result::Result<u64, &'static str> {
    let word = |reg| {
        cfg.initial_regs
            .get(&reg)
            .ok_or("missing captured stack pointer or link register")
            .map(Bits::low_u64)
    };
    let mut addr = word(cfg.sp_reg)?;
    if let Some(link) = cfg.link_reg {
        return word(link);
    }
    let mut bytes = [0; 8];
    let width = usize::from(cfg.addr_bits / 8);
    for byte in &mut bytes[..width] {
        let i = capture.memory.partition_point(|r| r.addr <= addr);
        *byte = i
            .checked_sub(1)
            .and_then(|i| {
                let region = &capture.memory[i];
                region.bytes.get(usize::try_from(addr - region.addr).ok()?)
            })
            .copied()
            .ok_or("captured return slot is unmapped")?;
        addr = addr
            .checked_add(1)
            .ok_or("captured return slot overflows")?;
    }
    Ok(match cfg.endian {
        Endian::Little => u64::from_le_bytes(bytes),
        Endian::Big => u64::from_be_bytes(bytes) >> (64 - cfg.addr_bits),
    })
}

fn install_capture(
    cfg: &mut SandboxConfig,
    capture: &Snapshot,
) -> std::result::Result<usize, String> {
    let mut image_only = Vec::new();
    for mut image in std::mem::take(&mut cfg.regions) {
        let base = image.start;
        let end = base
            .checked_add(image.bytes.len() as u64)
            .ok_or("image region range overflows address space")?;
        let first = capture
            .memory
            .partition_point(|r| r.addr.saturating_add(r.bytes.len() as u64) <= base);
        let mut cursor = base;
        for region in capture.memory[first..].iter().take_while(|r| r.addr < end) {
            let region_end = region
                .addr
                .checked_add(region.bytes.len() as u64)
                .ok_or("snapshot memory range overflows address space")?;
            let start = region.addr.max(base);
            let past = end.min(region_end);
            if region.writable
                || region.bytes[(start - region.addr) as usize..(past - region.addr) as usize]
                    != image.bytes[(start - base) as usize..(past - base) as usize]
            {
                return Err(format!(
                    "snapshot memory overlaps immutable image at {start:#x} with writable or modified bytes"
                ));
            }
            if cursor < start {
                image_only.push(MemoryRegion {
                    start: cursor,
                    bytes: image.bytes[(cursor - base) as usize..(start - base) as usize].to_vec(),
                    writable: image.writable,
                    name: image.name.clone(),
                });
            }
            cursor = past;
        }
        if cursor < end {
            if cursor != base {
                image.bytes.drain(..(cursor - base) as usize);
                image.start = cursor;
            }
            image_only.push(image);
        }
    }
    cfg.regions = image_only;
    let first = cfg.regions.len();
    let used = cfg
        .regions
        .iter()
        .try_fold(0usize, |acc, r| acc.checked_add(r.bytes.len()))
        .ok_or("snapshot and image exceed the 128 MiB eval cap")?;
    let mut remaining = MAX_MAPPED_BYTES
        .checked_sub(used)
        .ok_or("snapshot and image exceed the 128 MiB eval cap")?;
    for region in &capture.memory {
        remaining = remaining
            .checked_sub(region.bytes.len())
            .ok_or("snapshot and image exceed the 128 MiB eval cap")?;
        cfg.regions.push(MemoryRegion {
            start: region.addr,
            bytes: region.bytes.clone(),
            writable: region.writable,
            name: "captured-memory".into(),
        });
    }
    Ok(first)
}
