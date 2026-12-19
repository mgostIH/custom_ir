//! Audit output shared by the CLI and MCP.
use std::io::Write;

use ir_index::audit::{BlastRadiusReport, CallerReport, LayoutKind, OverlapProvenance};
use serde::Serialize;

use crate::format::TextFormat;
use super::{Mode, arithmetic::BranchReport, rom_tables::RomTableReport};

fn json(out: &mut impl Write, mode: Mode, report: &impl Serialize) -> Result<(), String> {
    #[derive(Serialize)]
    struct Output<'a, T> { mode: Mode, #[serde(flatten)] report: &'a T }
    let output = Output { mode, report };
    ir_index::display::write_address_json(out, &output).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

pub(super) fn outliers(out: &mut impl Write, format: TextFormat, report: CallerReport) -> Result<(), String> {
    if format == TextFormat::Json { return json(out, Mode::OutlierCallers, &report); }
    writeln!(out, "Direct sites: {}; truncated callers: {}; majority groups: {}; outliers: {} (showing {})",
        report.direct_sites, report.truncated_callers, report.groups_with_majority, report.outlier_count,
        report.outliers.len()).map_err(|e| e.to_string())?;
    for r in report.outliers {
        writeln!(out, "{} at {} -> {} {} ({}) site [{:#x}, {:#x}] outside majority [{:#x}, {:#x}] ({}/{} callers)",
            r.caller, r.call_pc, r.callee, r.register_name, r.argument_group, r.site_interval.0, r.site_interval.1,
            r.majority_interval.0, r.majority_interval.1, r.supporting_callers, r.callers).map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub(super) fn arithmetic(out: &mut impl Write, format: TextFormat, report: BranchReport) -> Result<(), String> {
    if format == TextFormat::Json { return json(out, Mode::ArithmeticAnomalies, &report); }
    writeln!(out, "Functions: {}/{}; skipped: {} (showing {}); branches checked: {}; divisions checked: {}; SAT calls: {}; ticks: {}/{}; dead edges: {} (showing {}); div-zero: {} (showing {})",
        report.visited, report.selected, report.skipped_count, report.skipped.len(), report.checked_branches, report.checked_divisions,
        report.sat_calls, report.ticks, report.max_ticks, report.dead_edge_count, report.dead_edges.len(),
        report.div_zero_count, report.div_zeros.len()).map_err(|e| e.to_string())?;
    writeln!(out, "max_calls: {}; budget_exhausted: {}; calls_exhausted: {}; ticks_exhausted: {}",
        report.max_calls, report.budget_exhausted, report.calls_exhausted, report.ticks_exhausted)
        .map_err(|e| e.to_string())?;
    writeln!(out, "per_function_ticks: {}; per_function_budget_hits: {}; skipped_trap_guards: {}; omitted branches: {}; omitted divisions: {}",
        report.per_function_ticks, report.per_function_budget_hits, report.skipped_trap_guards,
        report.omitted_branches, report.omitted_divisions).map_err(|e| e.to_string())?;
    writeln!(out, "Lift attempts: {}/{}; prefiltered: {}{}", report.lift_attempts, report.max_lift_attempts,
        report.prefiltered, if report.lift_limit_reached { " (attempt cap reached)" } else { "" }).map_err(|e| e.to_string())?;
    for (start, end) in &report.boot_rodata {
        writeln!(out, "Immutable boot premise [{start:#x}, {end:#x})").map_err(|e| e.to_string())?;
    }
    for pc in &report.inspected { writeln!(out, "Inspected {pc}").map_err(|e| e.to_string())?; }
    writeln!(out, "numeric_admitted: {}", report.numeric_admitted).map_err(|e| e.to_string())?;
    if let Some(reason) = report.numeric_rejection {
        writeln!(out, "Index numeric facts withheld: {reason}").map_err(|e| e.to_string())?;
    }
    writeln!(out,"Observed caller ranges: {} inspected; conditional attempts: {}; branch exclusions: {} (showing {}, omitted {}, truncated={})",
        report.range_inspections.len(),report.conditional_attempts,report.conditional_edge_count,report.conditional_edges.len(),
        report.conditional_omitted,report.conditional_truncated).map_err(|e|e.to_string())?;
    for (pc,block,target) in report.return_ranges {
        writeln!(out,"{pc} bb{block}: normal return range from {target} (not replay evidence)").map_err(|e|e.to_string())?;
    }
    for r in report.conditional_edges {
        writeln!(out,"{} bb{}: condition={} -> bb{} excluded conditionally; caller_ranges={} callers_closed={:?} return_ranges={} private_stack={} normal_continuation_no_reentry={}",
            r.edge.function,r.edge.block,r.edge.dead_condition,r.edge.dead_target,r.caller_ranges,r.edge.callers_closed,
            r.return_ranges,r.private_stack,r.normal_continuation_no_reentry).map_err(|e|e.to_string())?;
    }
    for r in report.dead_edges {
        write!(out, "{} bb{}", r.function, r.block).map_err(|e| e.to_string())?;
        if let Some(pc) = r.pc { write!(out, " at {pc}").map_err(|e| e.to_string())?; }
        writeln!(out, ": condition={} -> bb{} UNSAT callers_closed={:?}", r.dead_condition, r.dead_target, r.callers_closed).map_err(|e| e.to_string())?;
    }
    for d in report.div_zeros {
        write!(out, "{} bb{}:{}", d.function, d.block, d.instruction).map_err(|e| e.to_string())?;
        if let Some(pc) = d.pc { write!(out, " at {pc}").map_err(|e| e.to_string())?; }
        writeln!(out, ": {} divisor==0 SAT (replayed={}) matches_caller_ranges={:?} callers_closed={:?}",
            d.op, d.replayed,d.matches_caller_ranges,d.callers_closed).map_err(|e| e.to_string())?;
    }
    for (pc, why) in report.skipped { writeln!(out, "Skipped {pc}: {why}").map_err(|e| e.to_string())?; }
    Ok(())
}

pub(super) fn rom_tables(out: &mut impl Write, format: TextFormat, report: RomTableReport) -> Result<(), String> {
    if format == TextFormat::Json { return json(out, Mode::RomTableTargets, &report); }
    writeln!(out, "Tables checked: {}; unknown-bound tables: {}; OOB entries checked: {}; writable RAM targets: {} (showing {}){}",
        report.tables_checked, report.unknown_bound_tables, report.entries_checked, report.ram_target_count,
        report.ram_targets.len(), if report.work_truncated { " [work cap reached]" } else { "" })
        .map_err(|e| e.to_string())?;
    for (start, end) in &report.boot_rodata {
        writeln!(out, "Immutable boot premise [{start:#x}, {end:#x})").map_err(|e| e.to_string())?;
    }
    writeln!(out, "numeric_admitted: {}", report.numeric_admitted).map_err(|e| e.to_string())?;
    if let Some(reason) = report.numeric_rejection {
        writeln!(out, "Index numeric facts withheld: {reason}").map_err(|e| e.to_string())?;
    }
    for bound in report.caller_bounds {
        writeln!(out,"table {:#x} in {}: caller_bound={:?}",bound.table_base,bound.function,bound.caller_bound)
            .map_err(|e|e.to_string())?;
    }
    for hit in report.ram_targets {
        write!(out, "table {:#x} (stride {}, in-bounds {}..={}) idx {} at {:#x} -> ctx{}:{:#x} ({}) in {}",
            hit.table_base, hit.stride, hit.in_bounds_range.0, hit.in_bounds_range.1, hit.index,
            hit.entry_addr, hit.target_context, hit.target, hit.region, hit.function).map_err(|e| e.to_string())?;
        if let Some(pc) = hit.site_pc { write!(out, " site {pc}").map_err(|e| e.to_string())?; }
        writeln!(out, " {} caller_bound={:?}", hit.guard,hit.caller_bound).map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub(super) fn blast_radius(out: &mut impl Write, format: TextFormat, report: BlastRadiusReport) -> Result<(), String> {
    if format == TextFormat::Json { return json(out, Mode::BlastRadius, &report); }
    writeln!(out, "Function {} ({}): writes {} (complete={}, unbounded={}, unsupported={}, unmapped={}, budget_interrupted={}, not_attempted={}); unlisted={}, delegation_truncated={}, work_truncated={}; overlapped layouts: {} (showing {})",
        report.function, report.function_name, report.writes_considered, report.complete, report.unbounded,
        report.unsupported, report.unmapped, report.budget_interrupted, report.not_attempted,
        report.unlisted_writes, report.delegation_truncated, report.work_truncated,
        report.overlap_count, report.overlaps.len()).map_err(|e| e.to_string())?;
    if !report.coverage_complete {
        writeln!(out, "Incomplete coverage (writer_effects_complete={}, unattributed_writes={}, {} incomplete layout observations); absence of overlap does not prove disjointness",
            report.writer_effects_complete, report.unattributed_writes, report.incomplete_observations).map_err(|e| e.to_string())?;
    }
    for ov in report.overlaps {
        let kind = match ov.layout_kind { LayoutKind::Global => "global", LayoutKind::PointerCell => "pointer-cell" };
        write!(out, "  {kind} {:#x}", ov.global_base).map_err(|e| e.to_string())?;
        if let (Some(width), Some(bits)) = (ov.cell_width, ov.cell_address_bits) {
            write!(out, " storage=bv{width} address=bv{bits}").map_err(|e| e.to_string())?;
        }
        if let Some(name) = &ov.global_name { write!(out, " ({name})").map_err(|e| e.to_string())?; }
        write!(out, " layout={}", ov.layout_id).map_err(|e| e.to_string())?;
        for fact in ov.provenance {
            write!(out, " {}", match fact {
                OverlapProvenance::WithinDeclaredExtent => "within_declared_extent",
                OverlapProvenance::ObservedOutsideExtent => "observed_outside_extent",
            }).map_err(|e| e.to_string())?;
        }
        if !ov.global_envelope_complete { write!(out, " partial").map_err(|e| e.to_string())?; }
        write!(out, " env[{:#x}..={:#x}] overlap[{:#x}..={:#x}] readers({})",
            ov.global_envelope_inclusive.0, ov.global_envelope_inclusive.1,
            ov.overlap_inclusive.0, ov.overlap_inclusive.1,
            ov.downstream_readers.len()).map_err(|e| e.to_string())?;
        if !ov.downstream_readers.is_empty() {
            write!(out, ": ").map_err(|e| e.to_string())?;
            for (i, r) in ov.downstream_readers.iter().take(8).enumerate() {
                if i > 0 { write!(out, ", ").map_err(|e| e.to_string())?; }
                write!(out, "{}({})", r.name, r.function).map_err(|e| e.to_string())?;
            }
            if ov.downstream_readers.len() > 8 {
                write!(out, ", +{} more", ov.downstream_readers.len() - 8).map_err(|e| e.to_string())?;
            }
        }
        writeln!(out).map_err(|e| e.to_string())?;
    }
    Ok(())
}
