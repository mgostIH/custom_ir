//! Bounded ROM dispatch table scans.
use std::collections::BTreeSet;

use ir_analysis::Pc;
use ir_index::{NumericRejection, WorkspaceSession, audit::rom_table_candidates};
use serde::Serialize;

use crate::check::BoundImage;

const MAX_TOTAL_OOB_ENTRIES: usize = 65_536;

/// Guard evidence for a candidate table target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum RomTableGuard {
    GuardedByClosedCallers, GuardedLocally, ObservedCallersOnly, PossibleCallerBoundByTableGeometry,
    UnguardedOrCallerBound,
}

ir_analysis::diagnostic_strings! { RomTableGuard {
    GuardedByClosedCallers => "guarded_by_closed_callers",
    GuardedLocally => "guarded_locally",
    ObservedCallersOnly => "observed_callers_only",
    PossibleCallerBoundByTableGeometry => "possible_caller_bound_by_table_geometry",
    UnguardedOrCallerBound => "unguarded_or_caller_bound",
} }

#[test]
fn rom_table_guard_wire_names() {
    use RomTableGuard::*;
    for tag in [
        GuardedByClosedCallers, GuardedLocally, ObservedCallersOnly, PossibleCallerBoundByTableGeometry,
        UnguardedOrCallerBound,
    ] {
        let wire = format!("\"{}\"", tag.as_str());
        assert_eq!(serde_json::to_string(&tag).expect("serialize tag"), wire);
        assert_eq!(serde_json::from_str::<RomTableGuard>(&wire).expect("deserialize tag"), tag);
        assert!(serde_json::from_str::<RomTableGuard>(&format!("{{{wire}:null}}")).is_err());
    }
    assert!(serde_json::from_str::<RomTableGuard>(r#""unknown_tag""#).is_err());
}

#[derive(Serialize)]
pub(super) struct RomTableHit {
    pub(super) function: Pc,
    pub(super) site_pc: Option<Pc>,
    pub(super) table_base: u64,
    pub(super) stride: u64,
    pub(super) in_bounds_range: (u64, u64),
    pub(super) index: u64,
    pub(super) entry_addr: u64,
    pub(super) raw_word: u64,
    pub(super) target_context: u32,
    pub(super) target: u64,
    pub(super) region: &'static str,
    pub(super) guard: RomTableGuard,
    pub(super) caller_bound: Option<ir_index::audit::CallerBound>,
}

#[derive(Default, Serialize)]
pub(super) struct RomTableReport {
    pub(super) numeric_admitted: bool,
    pub(super) numeric_rejection: Option<NumericRejection>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(super) boot_rodata: Vec<(u64, u64)>,
    pub(super) max_oob_indices: usize,
    pub(super) tables_checked: usize,
    pub(super) unknown_bound_tables: usize,
    pub(super) caller_bound_tables: usize,
    pub(super) caller_bounds: Vec<ir_index::audit::RomTableCandidate>,
    pub(super) entries_checked: usize,
    pub(super) work_truncated: bool,
    pub(super) ram_target_count: usize,
    pub(super) ram_targets: Vec<RomTableHit>,
}

pub(super) fn scan(
    session: &mut WorkspaceSession, image: &BoundImage<'_, '_>, selectors: &[String],
    max_oob_indices: usize, limit: usize,
) -> Result<RomTableReport, String> {
    let selected = selectors.iter().map(|s| session.select_entry(s, None)).collect::<Result<BTreeSet<_>, _>>()?;
    let index = session.report_snapshot()?;
    image.image.check_index(&index.header)?;
    let memory = ir_workbench::claim::MachineMemory::for_audit(image.image,index)?;
    let verified_boot = match index.header.semantic_contract.admission.readonly_sha256 {
        Some(expected) => image.image.verify_boot_ranges(
            &index.header.semantic_contract.boot_rodata,
            expected,
            |spans| ir_index::ImageAdmission::from_ranges(image.image.executable().ranges(), spans).readonly_sha256,
        )?,
        None => None,
    };
    let admission = memory.audit_admission(index);
    let boot = &index.header.semantic_contract.boot_rodata;
    let candidates = rom_table_candidates(index, &selected, admission.token());
    let mut report = RomTableReport { numeric_admitted: admission.token().is_some(), numeric_rejection: admission.rejection(),
        max_oob_indices, boot_rodata: boot.to_vec(), ..Default::default() };
    for c in candidates {
        let ptr_bytes = usize::from(c.ptr_bits / 8);
        let first_probe = match c.in_bounds_range {
            Some((lo, _)) => match lo.checked_mul(c.stride).and_then(|off| c.table_base.checked_add(off)) {
                Some(addr) => addr,
                None => continue,
            },
            None => c.table_base,
        };
        if image.image.read_readonly_word(first_probe, ptr_bytes, c.big_endian, verified_boot.as_ref()).is_none() {
            continue;
        }
        if c.caller_bound.is_some() {
            report.caller_bound_tables += 1;
            if report.caller_bounds.len() < limit { report.caller_bounds.push(c.clone()); }
        }
        let Some(bounds @ (_, hi)) = c.in_bounds_range else {
            report.unknown_bound_tables += 1;
            continue;
        };
        report.tables_checked += 1;
        let Some(start_idx) = hi.checked_add(1) else { continue; };
        let end = start_idx.saturating_add(max_oob_indices as u64);
        for idx in start_idx..end {
            if report.entries_checked >= MAX_TOTAL_OOB_ENTRIES {
                report.work_truncated = true;
                return Ok(report);
            }
            let Some(entry_addr) = idx.checked_mul(c.stride).and_then(|off| c.table_base.checked_add(off)) else { break; };
            let Some(raw_word) = image.image.read_readonly_word(entry_addr, ptr_bytes, c.big_endian, verified_boot.as_ref()) else { break; };
            report.entries_checked += 1;
            let Some(decoded) = image.image.decode_code_target(raw_word, c.ptr_bits, c.site_pc, c.function.0) else { continue; };
            if boot.get(boot.partition_point(|&(_, end)| end <= decoded.pc)).is_some_and(|&(start, _)| start <= decoded.pc) {
                continue;
            }
            if let Some(region) = image.image.writable_ram_region(decoded.pc) {
                report.ram_target_count += 1;
                if report.ram_targets.len() < limit {
                    report.ram_targets.push(RomTableHit {
                        function: c.function, site_pc: c.site_pc, table_base: c.table_base,
                        stride: c.stride, in_bounds_range: bounds, index: idx,
                        entry_addr, raw_word, target_context: decoded.context.0,
                        target: decoded.pc, region,
                        caller_bound: c.caller_bound,
                        guard: if c.local_guard_upper.is_some_and(|upper| idx > upper) {
                            RomTableGuard::GuardedLocally
                        } else if let Some(b) = c.caller_bound.filter(|b| idx > b.upper) {
                            if !b.exact_producer { RomTableGuard::PossibleCallerBoundByTableGeometry }
                            else if b.callers_closed { RomTableGuard::GuardedByClosedCallers } else { RomTableGuard::ObservedCallersOnly }
                        } else { RomTableGuard::UnguardedOrCallerBound },
                    });
                }
            }
        }
    }
    Ok(report)
}
