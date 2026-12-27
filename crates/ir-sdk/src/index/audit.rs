//! Bounded ROM dispatch table scans.
use std::collections::BTreeSet;

use ir_analysis::Pc;
use ir_index::{NumericRejection, WorkspaceSession, audit::rom_table_candidates};
use serde::Serialize;

use crate::error::{Result, SdkError};
use ir_image::AdmittedImage;
pub use ir_index::audit::{BlastRadiusReport, CallerBound, CallerReport, RomTableCandidate};

pub use ir_index::overlay::PcSelector;

/// Resolve both unqualified PCs and either explicit guest-coordinate spelling.
pub fn parse_site_pc(text: &str) -> Result<PcSelector> {
    let invalid =
        || SdkError::invalid_argument("expected hex PC[/ctxN] or CTX:PC (at most 64 bytes)");
    if text.len() > 64 {
        return Err(invalid());
    }
    if let Some((ctx, addr)) = text.split_once(':') {
        let context = ctx
            .strip_prefix("0x")
            .or_else(|| ctx.strip_prefix("0X"))
            .map_or_else(|| ctx.parse::<u32>(), |hex| u32::from_str_radix(hex, 16))
            .map_err(|_| invalid())?;
        let pc = ir_index::overlay::parse_address(addr).ok_or_else(invalid)?;
        return Ok(PcSelector {
            context: Some(context),
            pc,
        });
    }
    PcSelector::parse(text).ok_or_else(invalid)
}
pub use ir_workbench::claim::arithmetic::{AuditRequest as ArithmeticRequest, BranchReport};

pub enum Audit<'a> {
    OutlierCallers {
        min_callers: usize,
        min_majority: f64,
        exclude_pointers: bool,
    },
    BlastRadius {
        function: &'a str,
        site: Option<ir_index::overlay::PcSelector>,
        index_range: Option<(u64, u64)>,
    },
    Arithmetic {
        image: &'a AdmittedImage,
        request: ArithmeticRequest<'a>,
    },
    RomTables {
        image: &'a AdmittedImage,
        functions: &'a [String],
        max_oob_indices: usize,
    },
}

#[derive(Serialize)]
#[serde(untagged)]
pub enum Report {
    OutlierCallers(CallerReport),
    BlastRadius(BlastRadiusReport),
    Arithmetic(BranchReport),
    RomTables(RomTableReport),
}

pub fn audit(session: &mut WorkspaceSession, request: Audit<'_>, limit: usize) -> Result<Report> {
    if !(1..=4096).contains(&limit) {
        return Err(SdkError::invalid_argument(
            "audit limit must be in 1..=4096",
        ));
    }
    match &request {
        Audit::Arithmetic { request: r, .. } => {
            let cap = r.max_functions.unwrap_or(16);
            let ticks = ir_sat::path::Limits::default().max_ticks;
            if !(1..=1024).contains(&cap) || r.functions.len() > cap {
                return Err(SdkError::invalid_argument(
                    "max_functions must be in 1..=1024 and cover all selectors",
                ));
            }
            if r.max_ticks.is_some_and(|n| !(1..=ticks).contains(&n))
                || r.per_function_ticks == Some(0)
            {
                return Err(SdkError::invalid_argument(
                    "invalid arithmetic audit tick budget",
                ));
            }
        }
        Audit::RomTables {
            functions,
            max_oob_indices,
            ..
        } if functions.len() > 1024 || !(1..=4096).contains(max_oob_indices) => {
            return Err(SdkError::invalid_argument(
                "ROM audit permits 1024 selectors and 1..=4096 probes per table",
            ));
        }
        Audit::OutlierCallers {
            min_callers,
            min_majority,
            ..
        } if *min_callers < 2 || !(*min_majority > 0.5 && *min_majority <= 1.0) => {
            return Err(SdkError::invalid_argument(
                "outlier audit requires two or more callers and a majority in (0.5, 1]",
            ));
        }
        Audit::RomTables { .. } | Audit::OutlierCallers { .. } | Audit::BlastRadius { .. } => {}
    }
    Ok(match request {
        Audit::OutlierCallers {
            min_callers,
            min_majority,
            exclude_pointers,
        } => Report::OutlierCallers(ir_index::audit::outlier_callers(
            session.report_snapshot()?,
            min_callers,
            min_majority,
            limit,
            exclude_pointers,
        )?),
        Audit::BlastRadius {
            function,
            site,
            index_range,
        } => {
            let entry = session.select_entry(function, None)?;
            let index = session.report_snapshot()?;
            let pc = site
                .map(|s| {
                    ir_index::GuestSite::resolve(
                        index.header.guest_abi().ok_or("unknown guest ABI")?,
                        s,
                    )
                    .map(|p| p.selector().resolve(entry.0))
                })
                .transpose()?;
            Report::BlastRadius(ir_index::audit::blast_radius(
                index,
                entry,
                pc,
                index_range,
                limit,
            )?)
        }
        Audit::Arithmetic { image, request } => {
            super::check_index_binding(image, session.header())?;
            if matches!(
                image.bytes(),
                ir_image::ImageBytes::Gba { symbols: None, .. }
            ) {
                return Err(SdkError::invalid_argument(
                    "arithmetic audit requires a matched GBA ELF and ROM",
                ));
            }
            Report::Arithmetic(crate::verify::audit_arithmetic(
                session, image, &request, limit,
            )?)
        }
        Audit::RomTables {
            image,
            functions,
            max_oob_indices,
        } => Report::RomTables(scan(session, image, functions, max_oob_indices, limit)?),
    })
}

const MAX_TOTAL_OOB_ENTRIES: usize = 65_536;

/// Guard evidence for a candidate table target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RomTableGuard {
    GuardedByClosedCallers,
    GuardedLocally,
    ObservedCallersOnly,
    PossibleCallerBoundByTableGeometry,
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
        GuardedByClosedCallers,
        GuardedLocally,
        ObservedCallersOnly,
        PossibleCallerBoundByTableGeometry,
        UnguardedOrCallerBound,
    ] {
        let wire = format!("\"{}\"", tag.as_str());
        assert_eq!(serde_json::to_string(&tag).expect("serialize tag"), wire);
        assert_eq!(
            serde_json::from_str::<RomTableGuard>(&wire).expect("deserialize tag"),
            tag
        );
        assert!(serde_json::from_str::<RomTableGuard>(&format!("{{{wire}:null}}")).is_err());
    }
    assert!(serde_json::from_str::<RomTableGuard>(r#""unknown_tag""#).is_err());
}

#[derive(Serialize)]
pub struct RomTableHit {
    pub function: Pc,
    pub site_pc: Option<Pc>,
    pub table_base: u64,
    pub stride: u64,
    pub in_bounds_range: (u64, u64),
    pub index: u64,
    pub entry_addr: u64,
    pub raw_word: u64,
    pub target_context: u32,
    pub target: u64,
    pub region: &'static str,
    pub guard: RomTableGuard,
    pub caller_bound: Option<ir_index::audit::CallerBound>,
}

#[derive(Default, Serialize)]
pub struct RomTableReport {
    pub numeric_admitted: bool,
    pub numeric_rejection: Option<NumericRejection>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub boot_rodata: Vec<(u64, u64)>,
    pub max_oob_indices: usize,
    pub tables_checked: usize,
    pub unknown_bound_tables: usize,
    pub caller_bound_tables: usize,
    pub caller_bounds: Vec<ir_index::audit::RomTableCandidate>,
    pub entries_checked: usize,
    pub work_truncated: bool,
    pub ram_target_count: usize,
    pub ram_targets: Vec<RomTableHit>,
}

fn scan(
    session: &mut WorkspaceSession,
    image: &AdmittedImage,
    selectors: &[String],
    max_oob_indices: usize,
    limit: usize,
) -> Result<RomTableReport> {
    let selected = selectors
        .iter()
        .map(|s| session.select_entry(s, None))
        .collect::<std::result::Result<BTreeSet<_>, _>>()?;
    let index = session.report_snapshot()?;
    super::check_index_binding(image, &index.header)?;
    let memory = ir_workbench::claim::MachineMemory::for_audit(image, index)?;
    let verified_boot = match index.header.semantic_contract.admission.readonly_sha256 {
        Some(expected) => {
            image.verify_boot_ranges(&index.header.semantic_contract.boot_rodata, expected)?
        }
        None => None,
    };
    let admission = memory.audit_admission(index);
    let boot = &index.header.semantic_contract.boot_rodata;
    let candidates = rom_table_candidates(index, &selected, admission.token());
    let mut report = RomTableReport {
        numeric_admitted: admission.token().is_some(),
        numeric_rejection: admission.rejection(),
        max_oob_indices,
        boot_rodata: boot.to_vec(),
        ..Default::default()
    };
    for c in candidates {
        let ptr_bytes = usize::from(c.ptr_bits / 8);
        let first_probe = match c.in_bounds_range {
            Some((lo, _)) => match lo
                .checked_mul(c.stride)
                .and_then(|off| c.table_base.checked_add(off))
            {
                Some(addr) => addr,
                None => continue,
            },
            None => c.table_base,
        };
        if image
            .read_readonly_word(first_probe, ptr_bytes, c.big_endian, verified_boot.as_ref())
            .is_none()
        {
            continue;
        }
        if c.caller_bound.is_some() {
            report.caller_bound_tables += 1;
            if report.caller_bounds.len() < limit {
                report.caller_bounds.push(c.clone());
            }
        }
        let Some(bounds @ (_, hi)) = c.in_bounds_range else {
            report.unknown_bound_tables += 1;
            continue;
        };
        report.tables_checked += 1;
        let Some(start_idx) = hi.checked_add(1) else {
            continue;
        };
        let end = start_idx.saturating_add(max_oob_indices as u64);
        for idx in start_idx..end {
            if report.entries_checked >= MAX_TOTAL_OOB_ENTRIES {
                report.work_truncated = true;
                return Ok(report);
            }
            let Some(entry_addr) = idx
                .checked_mul(c.stride)
                .and_then(|off| c.table_base.checked_add(off))
            else {
                break;
            };
            let Some(raw_word) = image.read_readonly_word(
                entry_addr,
                ptr_bytes,
                c.big_endian,
                verified_boot.as_ref(),
            ) else {
                break;
            };
            report.entries_checked += 1;
            let Some(decoded) =
                image.decode_code_target(raw_word, c.ptr_bits, c.site_pc, c.function.0)
            else {
                continue;
            };
            if boot
                .get(boot.partition_point(|&(_, end)| end <= decoded.pc))
                .is_some_and(|&(start, _)| start <= decoded.pc)
            {
                continue;
            }
            if let Some(region) = image.writable_ram_region(decoded.pc) {
                report.ram_target_count += 1;
                if report.ram_targets.len() < limit {
                    report.ram_targets.push(RomTableHit {
                        function: c.function,
                        site_pc: c.site_pc,
                        table_base: c.table_base,
                        stride: c.stride,
                        in_bounds_range: bounds,
                        index: idx,
                        entry_addr,
                        raw_word,
                        target_context: decoded.context.0,
                        target: decoded.pc,
                        region,
                        caller_bound: c.caller_bound,
                        guard: if c.local_guard_upper.is_some_and(|upper| idx > upper) {
                            RomTableGuard::GuardedLocally
                        } else if let Some(b) = c.caller_bound.filter(|b| idx > b.upper) {
                            if !b.exact_producer {
                                RomTableGuard::PossibleCallerBoundByTableGeometry
                            } else if b.callers_closed {
                                RomTableGuard::GuardedByClosedCallers
                            } else {
                                RomTableGuard::ObservedCallersOnly
                            }
                        } else {
                            RomTableGuard::UnguardedOrCallerBound
                        },
                    });
                }
            }
        }
    }
    Ok(report)
}
