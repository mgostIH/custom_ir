//! Index-backed statistics, bounded SAT arithmetic/branch proofs, ROM-table target
//! checks, and stride-preserving global write blast-radius queries.
use std::{collections::{BTreeMap, BTreeSet}, io::Write};

use ir_analysis::Pc;
use ir_index::NumericRejection;
use ir_core::{
    ast::{Binary, Binding, Block, BlockId, Edge, Inst, Op, Operand, Term, ValueId, Width},
    provenance::{Address, Site},
};
use ir_index::{WorkspaceSession, audit::{LayoutKind, OverlapProvenance, blast_radius, outlier_callers, rom_table_candidates}, overlay::PcSelector};

const AUDIT_DIV0_UDIV: u32 = 0x4155_4430;
const AUDIT_DIV0_SDIV: u32 = 0x4155_4431;
use ir_sat::{check::{Cmp, Rhs, Scope, Verdict}, path::{Limits, SolverBudget}, prune};
use serde::{Deserialize, Serialize};

use crate::{check::{self, BoundImage, BoundOptions}, format::TextFormat, guest, image_bytes::{self, Image, value}};

pub(super) const USAGE: &str = "\
Usage: custom-ir audit INDEX --outlier-callers [--min-majority P] [--min-callers N] [--exclude-pointers]
       custom-ir audit INDEX --arithmetic-anomalies ((--elf|--pe) PATH [--base HEX] | --real [PATH] | --n64 PATH)
                       [--function SELECTOR ...] [--max-functions N] [--max-ticks N]
                       [--per-function-ticks N] [--include-trap-guards] [--divisions-only]
       custom-ir audit INDEX --rom-table-targets ((--elf|--pe) PATH [--base HEX] | --real [PATH] | --n64 PATH)
                       [--function SELECTOR ...] [--max-oob-indices N]
       custom-ir audit INDEX --blast-radius --function SELECTOR
                       [--site 0xPC[/ctxN]] [--index-range LO..=HI]
All: [--cache QIDX] [--max-results N] [--format text|json]

--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).
Outliers: narrowest inclusive unsigned interval covering P (default 0.85,
0.5 < P <= 1) of at least N (default 4) distinct known direct callers per
callee input register. Ties are joined. Only exact indexed constants give site
intervals; unknowns count in the denominator. This is not a precondition.
Pointer tags are range matches, not types. --exclude-pointers skips groups
with a known constant in a mapped code or data range.

Arithmetic anomalies: dead conditional edges (UNSAT) and reachable division or
modulo by zero (SAT with ir-eval replay verification). Re-lift the matching
image (--real DIR requires the matched cartridge ELF and ROM). Skip declared
bodies and open CFGs. Check up to 16 branches and 16 div/rem ops per function
in context/PC order within each body. Prefer candidates with observed caller
ranges, scheduling smaller CFGs first within a sweep. Only closed flat-memory
exclusions are unconditional. Direct-call
proofs assume private stack slots, indexed normal returns and no re-entry
before the continuation. Numeric premises require matching immutable bytes
and code admission.
Default 16 functions (max 1024), 2000000 SAT ticks across the request.
The request allows 16 solver calls per requested function, minimum 512, max 16384.
Sweeps allow 250000 ticks per function by default; explicit selectors or a
one-function limit use the full allowance. --include-trap-guards includes
ISA memory-fault branches. --divisions-only checks only div/rem sites and
counts only bodies containing such sites toward the function limit.

ROM-table targets: scan indexed read-only dispatch tables over up to N
(default 64, max 4096) out-of-range indices and flag decoded entries landing
in writable RAM regions.

Blast radius: intersect bounded writes of --function (preserving stride gaps;
failing closed on unbounded writes) against the indexed global RAM map and
report overlapped globals and downstream readers.
All audit modes use --max-results N (default 128, range 1..=4096).";

pub(super) const MAX_FUNCTIONS: usize = 1024;
pub(super) const MAX_RESULTS: usize = 4096;
pub(super) const MAX_OOB_INDICES: usize = 4096;
const MAX_TOTAL_OOB_ENTRIES: usize = 65_536;
const MAX_OPTION_STR_LEN: usize = 64;

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Mode { OutlierCallers, ArithmeticAnomalies, RomTableTargets, BlastRadius }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    mode: Mode,
    #[serde(default)]
    format: TextFormat,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_results: Option<usize>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    min_majority: Option<f64>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    min_callers: Option<usize>,
    #[serde(default)]
    exclude_pointers: bool,
    #[serde(default)]
    pub functions: Vec<String>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_functions: Option<usize>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_ticks: Option<u64>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    per_function_ticks: Option<u64>,
    #[serde(default)]
    include_trap_guards: bool,
    #[serde(default)]
    divisions_only: bool,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_oob_indices: Option<usize>,
    #[serde(default, deserialize_with = "crate::mcp::present_string")]
    site: Option<String>,
    #[serde(default, deserialize_with = "crate::mcp::present_string")]
    index_range: Option<String>,
}

fn parse_u64_num(text: &str) -> Option<u64> {
    if text.is_empty() || text != text.trim() { return None; }
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

fn parse_index_range(text: &str) -> Result<(u64, u64), String> {
    if text.is_empty() || text.len() > MAX_OPTION_STR_LEN || text != text.trim() {
        return Err(format!("invalid --index-range {text:?}: expected compact LO..=HI (max {MAX_OPTION_STR_LEN} bytes)"));
    }
    let (lo, hi) = text.split_once("..=")
        .ok_or_else(|| format!("invalid --index-range {text:?}: expected LO..=HI"))?;
    let lo = parse_u64_num(lo).ok_or_else(|| format!("invalid lower bound in --index-range {text:?}"))?;
    let hi = parse_u64_num(hi).ok_or_else(|| format!("invalid upper bound in --index-range {text:?}"))?;
    if lo > hi { return Err(format!("invalid --index-range {text:?}: lower bound exceeds upper bound")); }
    Ok((lo, hi))
}

fn parse_site_pc(text: &str) -> Result<PcSelector, String> {
    if text.len() > MAX_OPTION_STR_LEN {
        return Err(format!("invalid --site: expected compact PC (max {MAX_OPTION_STR_LEN} bytes)"));
    }
    if let Some((ctx, pc)) = text.split_once(':') {
        let context = parse_u64_num(ctx).and_then(|v| u32::try_from(v).ok())
            .ok_or_else(|| format!("invalid context in --site {text:?}"))?;
        let pc = ir_index::overlay::parse_address(pc).ok_or_else(|| format!("invalid address in --site {text:?}"))?;
        return Ok(PcSelector { pc, context: Some(context) });
    }
    PcSelector::parse(text).ok_or_else(|| format!("invalid --site {text:?}: expected hex PC[/ctxN] or CTX:PC"))
}

impl Request {
    pub(super) fn validate(&self) -> Result<(), String> {
        if self.exclude_pointers && !matches!(self.mode, Mode::OutlierCallers) {
            return Err("--exclude-pointers requires --outlier-callers".into());
        }
        if !matches!(self.mode, Mode::ArithmeticAnomalies)
            && (self.per_function_ticks.is_some() || self.include_trap_guards || self.divisions_only)
        {
            return Err("--per-function-ticks, --include-trap-guards and --divisions-only require --arithmetic-anomalies".into());
        }
        if self.max_results.is_some_and(|n| !(1..=MAX_RESULTS).contains(&n)) {
            return Err(format!("max_results (--max-results) must be in 1..={MAX_RESULTS}"));
        }
        match self.mode {
            Mode::OutlierCallers => {
                if self.max_ticks.is_some() || self.max_functions.is_some() || !self.functions.is_empty()
                    || self.max_oob_indices.is_some() || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("unsupported option for --outlier-callers".into());
                }
                if self.min_callers.is_some_and(|n| n < 2) || self.min_majority.is_some_and(|p| !(p > 0.5 && p <= 1.0)) {
                    return Err("min_callers must be at least 2 and min_majority in (0.5, 1]".into());
                }
            }
            Mode::ArithmeticAnomalies => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_oob_indices.is_some() || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("unsupported option for --arithmetic-anomalies".into());
                }
                let cap = self.max_functions.unwrap_or(16);
                if !(1..=MAX_FUNCTIONS).contains(&cap) || self.functions.len() > cap {
                    return Err(format!("max_functions must be in 1..={MAX_FUNCTIONS} and cover all selectors"));
                }
                let ticks = Limits::default().max_ticks;
                if self.max_ticks.is_some_and(|n| !(1..=ticks).contains(&n)) {
                    return Err(format!("max_ticks must be in 1..={ticks}"));
                }
                if self.per_function_ticks == Some(0) {
                    return Err("per_function_ticks must be positive".into());
                }
            }
            Mode::RomTableTargets => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_ticks.is_some() || self.max_functions.is_some()
                    || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("unsupported option for --rom-table-targets".into());
                }
                if self.functions.len() > MAX_FUNCTIONS {
                    return Err(format!("at most {MAX_FUNCTIONS} function selectors supported"));
                }
                if self.max_oob_indices.is_some_and(|n| !(1..=MAX_OOB_INDICES).contains(&n)) {
                    return Err(format!("max_oob_indices must be in 1..={MAX_OOB_INDICES}"));
                }
            }
            Mode::BlastRadius => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_ticks.is_some() || self.max_functions.is_some()
                    || self.max_oob_indices.is_some()
                {
                    return Err("unsupported option for --blast-radius".into());
                }
                if self.functions.len() != 1 {
                    return Err("--blast-radius requires exactly one --function selector".into());
                }
                if let Some(site) = &self.site { parse_site_pc(site)?; }
                if let Some(range) = &self.index_range { parse_index_range(range)?; }
            }
        }
        Ok(())
    }

    pub(super) fn execute(&self, session: &mut WorkspaceSession, bound: Option<&BoundImage<'_, '_>>, out: &mut impl Write)
        -> Result<(), String> {
        let limit = self.max_results.unwrap_or(128);
        match self.mode {
            Mode::OutlierCallers => {
                let report = outlier_callers(session.report_snapshot()?, self.min_callers.unwrap_or(4),
                    self.min_majority.unwrap_or(0.85), limit, self.exclude_pointers)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
                writeln!(out, "Direct sites: {}; truncated callers: {}; majority groups: {}; outliers: {} (showing {})",
                    report.direct_sites, report.truncated_callers, report.groups_with_majority, report.outlier_count,
                    report.outliers.len()).map_err(|e| e.to_string())?;
                for r in report.outliers {
                    writeln!(out, "{} at {} -> {} {} ({}) site [{:#x}, {:#x}] outside majority [{:#x}, {:#x}] ({}/{} callers)",
                        r.caller, r.call_pc, r.callee, r.register_name, r.argument_group, r.site_interval.0, r.site_interval.1,
                        r.majority_interval.0, r.majority_interval.1, r.supporting_callers, r.callers).map_err(|e| e.to_string())?;
                }
            }
            Mode::ArithmeticAnomalies => {
                let image = bound.ok_or("arithmetic anomaly proofs require a matching guest image")?;
                // CLI and MCP both prove against the machine image alone.
                // A server's project may label the index, not change SAT premises.
                if image.project_data.is_some() {
                    return guest::with_image(image.image, None, None, |bare| self.execute(session, Some(bare), out));
                }
                if matches!(image.image, Image::Real { .. }) && image.cartridge.is_none() {
                    return Err("arithmetic anomaly audit requires a matched cartridge ELF and ROM".into());
                }
                let report = branches(session, image, self, limit)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
                writeln!(out, "Functions: {}/{}; skipped: {}; branches checked: {}; divisions checked: {}; SAT calls: {}; ticks: {}/{}; dead edges: {} (showing {}); div-zero: {} (showing {})",
                    report.visited, report.selected, report.skipped.len(), report.checked_branches, report.checked_divisions,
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
            }
            Mode::RomTableTargets => {
                let image = bound.ok_or("--rom-table-targets requires a matching guest image")?;
                image.image.check_index(session.header())?;
                let report = rom_tables(session, image, &self.functions, self.max_oob_indices.unwrap_or(64), limit)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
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
            }
            Mode::BlastRadius => {
                let entry = session.select_entry(&self.functions[0], None)?;
                let range = self.index_range.as_deref().map(parse_index_range).transpose()?;
                let index = session.report_snapshot()?;
                let site = self.site.as_deref().map(|s| ir_index::GuestSite::resolve(
                    index.header.guest_abi().ok_or("unknown guest ABI")?, parse_site_pc(s)?).map(ir_index::GuestSite::selector))
                    .transpose()?.map(|s| s.resolve(entry.0));
                let report = blast_radius(index, entry, site, range, limit)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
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
            }
        }
        Ok(())
    }
}

fn json(out: &mut impl Write, mode: Mode, report: &impl Serialize) -> Result<(), String> {
    #[derive(Serialize)]
    struct Output<'a, T> { mode: Mode, #[serde(flatten)] report: &'a T }
    let output = Output { mode, report };
    ir_index::display::write_address_json(out, &output).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

#[derive(Serialize)]
struct DeadEdge {
    function: Pc,
    block: u32,
    pc: Option<Pc>,
    dead_condition: bool,
    dead_target: u32,
    callers_closed: Option<bool>,
}

#[derive(Serialize)]
struct ConditionalEdge {
    #[serde(flatten)]
    edge: DeadEdge,
    caller_ranges: bool,
    return_ranges: bool,
    private_stack: bool,
    normal_continuation_no_reentry: bool,
}

#[derive(Serialize)]
struct DivZero {
    matches_caller_ranges: Option<bool>,
    callers_closed: Option<bool>,
    function: Pc,
    block: u32,
    instruction: usize,
    pc: Option<Pc>,
    op: &'static str,
    replayed: bool,
    entry_registers: BTreeMap<String, String>,
    entry_memory: BTreeMap<String, u8>,
}

#[derive(Default, Serialize)]
struct BranchReport {
    selected: usize,
    max_functions: usize,
    visited: usize,
    inspected: Vec<Pc>,
    range_inspections: Vec<(Pc,bool)>,
    numeric_admitted: bool,
    numeric_rejection: Option<NumericRejection>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    boot_rodata: Vec<(u64, u64)>,
    conditional_edges: Vec<ConditionalEdge>,
    conditional_attempts: usize,
    conditional_edge_count: usize,
    conditional_omitted: usize,
    conditional_truncated: bool,
    return_ranges: Vec<(Pc,u32,Pc)>,
    lift_attempts: usize,
    max_lift_attempts: usize,
    lift_limit_reached: bool,
    prefiltered: usize,
    skipped: Vec<(Pc, String)>,
    max_ticks: u64,
    per_function_ticks: u64,
    per_function_budget_hits: usize,
    skipped_trap_guards: usize,
    sat_calls: usize,
    max_calls: usize,
    ticks: u64,
    budget_exhausted: bool,
    calls_exhausted: bool,
    ticks_exhausted: bool,
    checked_branches: usize,
    omitted_branches: usize,
    dead_edge_count: usize,
    dead_edges: Vec<DeadEdge>,
    checked_divisions: usize,
    omitted_divisions: usize,
    div_zero_count: usize,
    div_zeros: Vec<DivZero>,
}

fn call_limit(max_functions: usize) -> usize {
    Limits::default().max_calls.max(max_functions.saturating_mul(16)).min(16_384)
}

fn exhausted(budget: &SolverBudget) -> bool {
    matches!(budget.remaining(), (0, _) | (_, 0..=3))
}

impl BranchReport {
    fn charge(&mut self, calls: usize, ticks: u64) {
        self.sat_calls += calls;
        self.ticks = self.ticks.saturating_add(ticks);
        self.calls_exhausted = self.sat_calls >= self.max_calls;
        self.ticks_exhausted = self.max_ticks.saturating_sub(self.ticks) < 4;
        self.budget_exhausted = self.calls_exhausted || self.ticks_exhausted;
    }

    // A site is checked once, after its last required query completes.
    fn branch(&mut self, budget: &SolverBudget, conditional_only: bool, caller_ranges: bool,
        solve: impl Fn(bool) -> Result<prune::Constancy<bool>, String>) -> Result<Option<(bool, bool)>, String> {
        use prune::Constancy::*;
        let mut conditional = conditional_only;
        loop {
            if exhausted(budget) {
                self.conditional_truncated |= conditional || caller_ranges;
                self.omitted_branches += 1;
                return Ok(None);
            }
            if conditional { self.conditional_attempts += 1; }
            match solve(conditional)? {
                Constant(live) => {
                    self.checked_branches += 1;
                    return Ok(Some((live, conditional)));
                }
                Interrupted(_) => {
                    self.conditional_truncated |= conditional || caller_ranges;
                    self.omitted_branches += 1;
                    return Ok(None);
                }
                NotEstablished if !conditional && caller_ranges => conditional = true,
                NotEstablished => {
                    self.checked_branches += 1;
                    return Ok(None);
                }
            }
        }
    }

    fn division(&mut self, budget: &SolverBudget, caller_ranges: bool,
        solve: impl Fn(bool) -> Result<Verdict, String>) -> Result<Option<ir_sat::check::Witness>, String> {
        let mut constrained = caller_ranges;
        while !exhausted(budget) {
            match solve(constrained)? {
                Verdict::Witnessed(witness) => {
                    self.checked_divisions += 1;
                    return Ok(Some(witness));
                }
                Verdict::Unknown(ir_sat::path::Unknown::Budget(_)) => break,
                Verdict::Unknown(_) | Verdict::Proved if constrained => constrained = false,
                Verdict::Unknown(_) | Verdict::Proved => {
                    self.checked_divisions += 1;
                    return Ok(None);
                }
            }
        }
        self.omitted_divisions += 1;
        Ok(None)
    }
}

/// Guard evidence for a candidate table target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum RomTableGuard {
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
struct RomTableHit {
    function: Pc,
    site_pc: Option<Pc>,
    table_base: u64,
    stride: u64,
    in_bounds_range: (u64, u64),
    index: u64,
    entry_addr: u64,
    raw_word: u64,
    target_context: u32,
    target: u64,
    region: &'static str,
    guard: RomTableGuard,
    caller_bound: Option<ir_index::audit::CallerBound>,
}

#[derive(Default, Serialize)]
struct RomTableReport {
    numeric_admitted: bool,
    numeric_rejection: Option<NumericRejection>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    boot_rodata: Vec<(u64, u64)>,
    max_oob_indices: usize,
    tables_checked: usize,
    unknown_bound_tables: usize,
    caller_bound_tables: usize,
    caller_bounds: Vec<ir_index::audit::RomTableCandidate>,
    entries_checked: usize,
    work_truncated: bool,
    ram_target_count: usize,
    ram_targets: Vec<RomTableHit>,
}

fn rom_tables(
    session: &mut WorkspaceSession, image: &BoundImage<'_, '_>, selectors: &[String],
    max_oob_indices: usize, limit: usize,
) -> Result<RomTableReport, String> {
    let selected = selectors.iter().map(|s| session.select_entry(s, None)).collect::<Result<BTreeSet<_>, _>>()?;
    let index = session.report_snapshot()?;
    let verified = image.image.audit_boot_ranges(&index.header)?;
    let admission = image.audit_admission(index, verified.as_ref());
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
        if image.image.read_readonly_word(first_probe, ptr_bytes, c.big_endian, boot).is_none() {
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
            let Some(raw_word) = image.image.read_readonly_word(entry_addr, ptr_bytes, c.big_endian, boot) else { break; };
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

fn branches(session: &mut WorkspaceSession, image: &BoundImage<'_, '_>, request: &Request,
    limit: usize) -> Result<BranchReport, String> {
    let selected = request.functions.iter().map(|s| session.select_entry(s, None)).collect::<Result<BTreeSet<_>, _>>()?;
    let max_functions = request.max_functions.unwrap_or(16);
    let max_ticks = request.max_ticks.unwrap_or(2_000_000);
    let per_function_ticks = request.per_function_ticks.unwrap_or(
        if selected.is_empty() && max_functions > 1 { 250_000 } else { max_ticks }
    ).min(max_ticks);
    let index = session.report_snapshot()?;
    let boot = image.image.audit_boot_ranges(&index.header)?;
    let admission = image.audit_admission(index, boot.as_ref());
    let numeric = admission.token();
    let by_entry: BTreeMap<_,_> = index.functions.iter().map(|f| (f.entry,f)).collect();
    let mut functions: Vec<_> = index.functions.iter().filter(|f| selected.is_empty() || selected.contains(&f.entry)).collect();
    // A sub-budget bounds one outlier, but a prefix of large CFGs can still
    // consume the request. Prefer short jobs within each evidence class.
    let sweep = selected.is_empty() && max_functions > 1 && !request.divisions_only;
    functions.sort_unstable_by_key(|f| (!f.arithmetic_candidate, numeric.and_then(|token| token.callers(f)).is_none(),
        sweep.then_some((f.blocks, f.ops)), f.entry));
    if !selected.is_empty() && functions.len() != selected.len() { return Err("selector requires an indexed function body".into()); }
    let mut report = BranchReport { selected: functions.len(), max_functions, max_ticks,
        numeric_admitted: numeric.is_some(), numeric_rejection: admission.rejection(),
        boot_rodata: index.header.semantic_contract.boot_rodata.clone(),
        per_function_ticks, max_calls: call_limit(max_functions),
        max_lift_attempts: if request.divisions_only { 16 } else { 4 } * max_functions, ..Default::default() };
    report.charge(0, 0);
    let policy = prune::Budget::default();
    // In division-only mode do not issue speculative indirect-target SAT
    // queries while discovering bodies which may have no obligations at all.
    let mut discovery = policy.per_site;
    if request.divisions_only { discovery.max_calls = 0; }
    let faults = if request.include_trap_guards { Faults::None } else {
        match image.image {
            Image::N64 { .. } => Faults::Mips,
            Image::Elf(_) | Image::Pe(_) => Faults::X86,
            Image::Real { .. } => Faults::None,
        }
    };
    for f in functions {
        let remaining = max_ticks.saturating_sub(report.ticks);
        if report.budget_exhausted || report.visited == max_functions { break; }
        if f.declared_here || f.failure.is_some() || f.local_unresolved || f.unmodeled_here || f.effects.unknown_call
            || f.calls.iter().any(|c| c.kind == ir_index::EdgeKind::DirectExternal || c.kind == ir_index::EdgeKind::Direct
                && (request.divisions_only || numeric.and_then(|token| token.returns(by_entry.get(&c.target)?)).is_none()))
            || matches!(&image.image, Image::Elf(elf) if elf.linkage_stub(f.entry.1)) {
            report.prefiltered += 1;
            if !selected.is_empty() && report.skipped.len() < limit {
                report.skipped.push((f.entry, "unavailable, open or ineligible indexed body".into()));
            }
            continue;
        }
        if report.lift_attempts == report.max_lift_attempts { report.lift_limit_reached = true; break; }
        report.lift_attempts += 1;
        let address = Address::from(f.entry);
        // A body with calls is eligible only for a conditional proof. A
        // matched return bounds the normal continuation, not intermediate
        // visits to this body by a callee or any of its descendants.
        let conditional_call = f.calls.iter().any(|e| e.kind == ir_index::EdgeKind::Direct);
        let settings = BoundOptions { limits: discovery, private_stack: conditional_call, ..Default::default() };
        let allowance = remaining.min(per_function_ticks);
        let omitted_before = report.omitted_branches + report.omitted_divisions;
        let budget = SolverBudget::new(report.max_calls - report.sat_calls, allowance);
        let entry = ir_index::GuestCodePc::resolve(image.abi(), ir_index::overlay::PcSelector {
            pc: address.pc, context: Some(address.context.0),
        })?;
        let result = image.with_budget(entry, settings, &budget, boot.as_ref(), |subject| {
            if subject.entry != Some(address) { return Err("lifted entry context does not match index".into()); }
            if !conditional_call && subject.prepared.frame().is_some() {
                return Err("unconditional audit requires flat memory".into());
            }
            let body = subject.prepared.function();
            let mut returns = Vec::new();
            let mut premises = Vec::new();
            let open = if !conditional_call {
                check::open_transfer(subject,image.abi())?
            } else {
                let tokens = ir_analysis::extract::CallTokens::collect(body,image.abi());
                check::open_transfer_except(subject,image.abi(),|block,target| {
                    let target = Pc::from(target);
                    let Some(callee) = by_entry.get(&target) else { return false };
                    let Some(range) = numeric.and_then(|token| token.returns(callee)) else { return false };
                    let Some(source) = subject.provenance.get(&Site::Term(block)).and_then(|b| b.last()).map(|i| Pc::from(i.address)) else { return false };
                    if callee.declared || callee.proved_receipt || callee.linked_library || target == f.entry
                        || range.link_mode.is_some_and(|mode| tokens.bit(&body.blocks[block.0 as usize].term) != Some(mode))
                        || !f.calls.iter().any(|e| e.kind == ir_index::EdgeKind::Direct && e.target == target && e.source == source) {
                        return false;
                    }
                    returns.extend(range.registers.iter().filter_map(|fact| Some((block,ir_core::ast::RegId(fact.register),fact.domain()?))));
                    premises.push((f.entry,block.0,target));
                    true
                })?
            };
            if let Some(open) = open { return Err(open.to_string()); }
            let div_sites = if conditional_call { Vec::new() }
                else { ordered_divisions(body, &subject.provenance, policy.sites, &mut report) };
            if request.divisions_only && div_sites.is_empty() { return Ok(()); }
            let has_returns = !premises.is_empty();
            report.return_ranges.extend(premises);
            let scope = Scope::new(&subject.prepared, policy.per_site).with_solver_budget(&budget);
            let caller_ranges = numeric.and_then(|token| token.callers(f));
            let callers_closed = caller_ranges.map(|c| c.callers_closed);
            let ranges = check::entry_domains(caller_ranges)?;
            let constrained = scope.with_entry_ranges(&ranges)?;
            let candidates = if request.divisions_only { Vec::new() }
                else { ordered_branches(body, &subject.provenance, policy.sites, faults, conditional_call || !ranges.is_empty(), &mut report) };
            // A closed fallback may have no obligations after re-lifting.
            // Count the inspection but never report it as a solver check.
            report.visited += 1;
            if report.inspected.len() < limit { report.inspected.push(f.entry); }
            if let Some(closed) = callers_closed && report.range_inspections.len() < limit {
                report.range_inspections.push((f.entry,closed));
            }
            for (pc, at) in candidates {
                let Some((live, conditional)) = report.branch(&budget, conditional_call, !ranges.is_empty(), |conditional| {
                    if conditional { prune::excluded_branch(&constrained, at, &returns) }
                    else { prune::excluded_branch(&scope, at, &[]) }
                })? else { continue };
                if conditional {
                    report.conditional_edge_count += 1;
                    if report.conditional_edges.len() == limit {
                        report.conditional_omitted += 1;
                        report.conditional_truncated = true;
                        continue;
                    }
                } else { report.dead_edge_count += 1; }
                let Term::BranchIf { yes, no, .. } = &scope.function().blocks[at.0 as usize].term else { unreachable!() };
                let edge = DeadEdge { function: f.entry, block: at.0, pc, dead_condition: !live,
                    callers_closed, dead_target: if live { no.block.0 } else { yes.block.0 } };
                if conditional {
                    report.conditional_edges.push(ConditionalEdge { edge, caller_ranges:!ranges.is_empty(),
                        return_ranges:has_returns, private_stack:conditional_call, normal_continuation_no_reentry:has_returns });
                }
                else if report.dead_edges.len() + report.div_zeros.len() < limit { report.dead_edges.push(edge); }
            }
            for (pc, at, idx, op_name, marked_div0) in div_sites {
                // Prefer an observed-domain witness, falling back to the full domain.
                let Some(witness) = report.division(&budget, !ranges.is_empty(), |restricted| {
                    let s = if restricted { &constrained } else { &scope };
                    if marked_div0 { ir_sat::check::reach(s, at) } else { check_division_zero(s, at, idx) }
                })? else { continue };
                let matches_caller_ranges = caller_ranges.and_then(|c| c.matches(|r|
                    witness.registers.get(&ir_core::ast::RegId(r)).map(|v| v.low_u64())));
                report.div_zero_count += 1;
                if limit != 0 {
                    let entry_registers = witness.registers.iter()
                        .map(|(r, v)| (format!("reg{}", r.0), check::hex(v)))
                        .collect();
                    let entry_memory = witness.memory.iter()
                        .map(|(addr, &byte)| (format!("{addr:#x}"), byte))
                        .collect();
                    report.div_zeros.push(DivZero {
                        function: f.entry, block: at.0, instruction: idx, pc, op: op_name,
                        replayed: true, entry_registers, entry_memory, callers_closed, matches_caller_ranges,
                    });
                    report.div_zeros.sort_by_key(|d| d.matches_caller_ranges != Some(true));
                    if report.div_zeros.len() + report.dead_edges.len() > limit {
                        if report.div_zeros.last().is_some_and(|d| d.matches_caller_ranges == Some(true)) {
                            if report.dead_edges.pop().is_none() { report.div_zeros.pop(); }
                        } else { report.div_zeros.pop(); }
                    }
                }
            }
            Ok(())
        });
        // The backend charges at term boundaries. Account for the actual
        // work (even an overrun or failed lift), never the reserved allowance.
        let (calls, ticks) = budget.work();
        report.charge(calls, ticks);
        // An allowance below one gate can prevent the first query. It
        // should not turn an obligation-free lift into a budget hit.
        if allowance == per_function_ticks && budget.remaining().1 < 4
            && (calls != 0 || report.omitted_branches + report.omitted_divisions > omitted_before)
        {
            report.per_function_budget_hits += 1;
        }
        if let Err(why) = result && report.skipped.len() < limit { report.skipped.push((f.entry, why)); }
    }
    Ok(report)
}

fn is_zero_operand(f: &ir_core::ast::Function, op: &ir_core::ast::Operand) -> bool {
    match op {
        ir_core::ast::Operand::Imm(k) => k.to_le_bytes().iter().all(|&b| b == 0),
        ir_core::ast::Operand::Value(id) => f.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
            inst.results.iter().any(|r| r.id == *id)
                && matches!(&inst.op, Op::Const(k) if k.to_le_bytes().iter().all(|&b| b == 0))
        }),
    }
}

fn zero_compared_operand<'a>(f: &'a ir_core::ast::Function, cond: &'a ir_core::ast::Operand, depth: usize)
    -> Option<&'a ir_core::ast::Operand> {
    if depth == 0 { return None; }
    let ir_core::ast::Operand::Value(id) = *cond else { return None; };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == id) {
                return match inst.op {
                    Op::Binary(Binary::Eq | Binary::Ne) => match inst.args.as_slice() {
                        [a, b] if is_zero_operand(f, b) => Some(a),
                        [a, b] if is_zero_operand(f, a) => Some(b),
                        _ => None,
                    },
                    Op::Binary(Binary::Or) => inst.args.iter()
                        .find_map(|a| zero_compared_operand(f, a, depth - 1)),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
                    | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
                    | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => None,
                };
            }
        }
    }
    None
}

fn is_zero_div_trap_block(b: &ir_core::ast::Block) -> bool {
    matches!(b.term, Term::TrapExit(_))
        || b.insts.iter().any(|i| matches!(i.op, Op::Trap(_) | Op::ReadInput(..)))
}

fn operand_matches_divisor(
    f: &ir_core::ast::Function, candidate: &ir_core::ast::Operand, divisor: &ir_core::ast::Operand, depth: usize,
) -> bool {
    if candidate == divisor { return true; }
    if depth == 0 { return false; }
    let ir_core::ast::Operand::Value(div_id) = *divisor else { return false; };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == div_id) {
                // Only zero-preserving extensions preserve `x == 0 <=> ext(x) == 0`.
                return matches!(inst.op, Op::ZExt(_) | Op::SExt(_))
                    && inst.args.first().is_some_and(|a| operand_matches_divisor(f, candidate, a, depth - 1));
            }
        }
    }
    false
}

fn zero_eq_operand<'a>(f: &'a ir_core::ast::Function, cond: &'a Operand) -> Option<&'a Operand> {
    let Operand::Value(id) = *cond else { return None; };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == id) {
                return if matches!(inst.op, Op::Binary(Binary::Eq)) {
                    match inst.args.as_slice() {
                        [a, b] if is_zero_operand(f, b) => Some(a),
                        [a, b] if is_zero_operand(f, a) => Some(b),
                        _ => None,
                    }
                } else {
                    None
                };
            }
        }
    }
    None
}

fn zero_ne_operand<'a>(f: &'a ir_core::ast::Function, cond: &'a Operand) -> Option<&'a Operand> {
    let Operand::Value(id) = *cond else { return None; };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == id) {
                return if matches!(inst.op, Op::Binary(Binary::Ne)) {
                    match inst.args.as_slice() {
                        [a, b] if is_zero_operand(f, b) => Some(a),
                        [a, b] if is_zero_operand(f, a) => Some(b),
                        _ => None,
                    }
                } else {
                    None
                };
            }
        }
    }
    None
}

fn or_zero_eq_subcond(f: &ir_core::ast::Function, cond: &Operand, divisor: &Operand) -> Option<Operand> {
    let Operand::Value(id) = *cond else { return None; };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == id) && matches!(inst.op, Op::Binary(Binary::Or)) {
                for arg in &inst.args {
                    if let Some(raw) = zero_eq_operand(f, arg) && operand_matches_divisor(f, raw, divisor, 3) {
                        return Some(arg.clone());
                    }
                }
            }
        }
    }
    None
}

fn marked_div0_op(b: &Block) -> Option<(usize, &'static str)> {
    b.insts.iter().enumerate().find_map(|(i, inst)| {
        if inst.op == Op::ReadInput(AUDIT_DIV0_UDIV, Width::B8) { Some((i, "udiv")) }
        else if inst.op == Op::ReadInput(AUDIT_DIV0_SDIV, Width::B8) { Some((i, "sdiv")) }
        else { None }
    })
}

/// Tag the exact zero-divisor guard arm in a freshly lifted instruction unit before
/// cleanup can fold constant-zero divisions or merge them with quotient-overflow traps.
pub(crate) fn mark_div_zero_guards(unit: &mut arch_common::Lifted) {
    let has_div = unit.function.blocks.iter().flat_map(|b| &b.insts)
        .any(|i| matches!(i.op, Op::Binary(Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem)));
    if !has_div { return; }
    let mut next_id = unit.function.params.iter()
        .chain(unit.function.blocks.iter().flat_map(|b| b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))))
        .map(|r| r.id.0).max().unwrap_or(0).saturating_add(1);

    enum Action {
        Prepend { alt: BlockId, tag: u32, src: Option<std::sync::Arc<[ir_core::provenance::SourceInst]>> },
        SplitMipsSigned { pred: BlockId, alt: BlockId, zero_cond: Operand, tag: u32, src: Option<std::sync::Arc<[ir_core::provenance::SourceInst]>> },
    }
    let mut actions = Vec::new();
    let mut handled_preds = BTreeSet::new();
    let f = &unit.function;
    for (bi, b) in f.blocks.iter().enumerate() {
        let at = BlockId(bi as u32);
        let Some((div_idx, signed, divisor)) = b.insts.iter().enumerate().find_map(|(ii, i)| {
            if matches!(i.op, Op::Binary(Binary::UDiv | Binary::URem)) { Some((ii, false, &i.args[1])) }
            else if matches!(i.op, Op::Binary(Binary::SDiv | Binary::SRem)) { Some((ii, true, &i.args[1])) }
            else { None }
        }) else { continue; };
        let tag = if signed { AUDIT_DIV0_SDIV } else { AUDIT_DIV0_UDIV };
        for (pi, pb) in f.blocks.iter().enumerate() {
            let pred = BlockId(pi as u32);
            let Term::BranchIf { cond, yes, no } = &pb.term else { continue; };
            let src = unit.provenance.get(&Site::Inst(at, div_idx))
                .or_else(|| unit.provenance.get(&Site::Term(pred)))
                .or_else(|| unit.provenance.get(&Site::Term(at)))
                .cloned();
            if yes.block == at && is_zero_div_trap_block(&f.blocks[no.block.0 as usize])
                && zero_ne_operand(f, cond).is_some_and(|raw| operand_matches_divisor(f, raw, divisor, 3))
                && handled_preds.insert(pred)
            {
                actions.push(Action::Prepend { alt: no.block, tag, src });
                break;
            }
            if no.block == at && is_zero_div_trap_block(&f.blocks[yes.block.0 as usize]) {
                if zero_eq_operand(f, cond).is_some_and(|raw| operand_matches_divisor(f, raw, divisor, 3))
                    && handled_preds.insert(pred)
                {
                    actions.push(Action::Prepend { alt: yes.block, tag, src });
                    break;
                }
                if f.blocks[yes.block.0 as usize].params.is_empty()
                    && let Some(zero_cond) = or_zero_eq_subcond(f, cond, divisor)
                    && handled_preds.insert(pred)
                {
                    actions.push(Action::SplitMipsSigned { pred, alt: yes.block, zero_cond, tag, src });
                    break;
                }
            }
        }
    }

    for action in actions {
        let marker = Inst {
            results: vec![Binding { id: ValueId(next_id), width: Width::B8 }],
            op: Op::ReadInput(match &action { Action::Prepend { tag, .. } | Action::SplitMipsSigned { tag, .. } => *tag }, Width::B8),
            args: Vec::new(),
        };
        next_id = next_id.saturating_add(1);
        match action {
            Action::Prepend { alt, src, .. } => {
                let len = unit.function.blocks[alt.0 as usize].insts.len();
                for i in (0..len).rev() {
                    if let Some(bundle) = unit.provenance.remove(&Site::Inst(alt, i)) {
                        unit.provenance.insert(Site::Inst(alt, i + 1), bundle);
                    }
                }
                unit.function.blocks[alt.0 as usize].insts.insert(0, marker);
                if let Some(bundle) = src { unit.provenance.insert(Site::Inst(alt, 0), bundle); }
            }
            Action::SplitMipsSigned { pred, alt, zero_cond, src, .. } => {
                let mark_bb = BlockId(unit.function.blocks.len() as u32);
                unit.function.blocks.push(Block {
                    params: Vec::new(),
                    insts: vec![marker],
                    term: Term::Jump(Edge { block: alt, args: Vec::new() }),
                });
                if let Some(bundle) = src { unit.provenance.insert(Site::Inst(mark_bb, 0), bundle); }
                let split_bb = BlockId(unit.function.blocks.len() as u32);
                unit.function.blocks.push(Block {
                    params: Vec::new(),
                    insts: Vec::new(),
                    term: Term::BranchIf {
                        cond: zero_cond,
                        yes: Edge { block: mark_bb, args: Vec::new() },
                        no: Edge { block: alt, args: Vec::new() },
                    },
                });
                if let Term::BranchIf { yes, .. } = &mut unit.function.blocks[pred.0 as usize].term {
                    yes.block = split_bb;
                }
            }
        }
    }
}

fn division_guard_pred<'a>(
    f: &'a ir_core::ast::Function, at: BlockId, divisor: &ir_core::ast::Operand,
) -> Option<(BlockId, &'a ir_core::ast::Operand)> {
    for (bi, b) in f.blocks.iter().enumerate() {
        let pred = BlockId(bi as u32);
        let Term::BranchIf { cond, yes, no } = &b.term else { continue; };
        let alt = if yes.block == at { no.block } else if no.block == at { yes.block } else { continue; };
        if !is_zero_div_trap_block(&f.blocks[alt.0 as usize]) { continue; }
        if let Some(raw_divisor) = zero_compared_operand(f, cond, 3)
            && operand_matches_divisor(f, raw_divisor, divisor, 3)
        {
            return Some((pred, raw_divisor));
        }
    }
    None
}

/// Check whether a division/remainder instruction can execute with a zero divisor.
/// Lifters (e.g. x86 `div`/`idiv`, MIPS `div`/`divu`) emit an internal
/// zero-divisor guard branch to a trap/unpredictable block immediately before
/// the `udiv`/`sdiv` block; when present and tied directly to the divisor operand,
/// assert `divisor != 0` at that guard terminator.
fn check_division_zero(
    scope: &Scope<'_, '_>, at: BlockId, idx: usize,
) -> Result<Verdict, String> {
    let f = scope.function();
    let divisor = &f.blocks[at.0 as usize].insts[idx].args[1];
    if let Some((pred, raw_divisor)) = division_guard_pred(f, at, divisor) {
        return ir_sat::check::assert(scope, pred, raw_divisor, Cmp::Ne, Rhs::constant(0));
    }
    ir_sat::check::assert_before(scope, Site::Inst(at, idx), divisor, Cmp::Ne, Rhs::constant(0))
}

fn ordered_divisions(f: &ir_core::ast::Function, source: &ir_core::provenance::Provenance,
    cap: usize, report: &mut BranchReport) -> Vec<(Option<Pc>, BlockId, usize, &'static str, bool)> {
    let mut sites = Vec::new();
    let mut seen_pcs = BTreeSet::new();
    // Pass 1: cause-specific zero-divisor sites preserved through cleanup.
    for (bi, b) in f.blocks.iter().enumerate() {
        let at = BlockId(bi as u32);
        if let Some((idx, op_name)) = marked_div0_op(b) {
            let pc = source.get(&Site::Inst(at, idx))
                .or_else(|| source.get(&Site::Term(at)))
                .and_then(|s| s.last()).map(|i| Pc::from(i.address));
            if let Some(p) = pc && !seen_pcs.insert(p) { continue; }
            sites.push((pc, at, idx, op_name, true));
        }
    }
    // Pass 2: fallback for unguarded/standalone IR divisions without a marked guard arm.
    for (bi, b) in f.blocks.iter().enumerate() {
        let at = BlockId(bi as u32);
        for (ii, inst) in b.insts.iter().enumerate() {
            let op_name = match inst.op {
                Op::Binary(Binary::UDiv) => "udiv",
                Op::Binary(Binary::SDiv) => "sdiv",
                Op::Binary(Binary::URem) => "urem",
                Op::Binary(Binary::SRem) => "srem",
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
                | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
                | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => continue,
            };
            let pc = source.get(&Site::Inst(at, ii))
                .or_else(|| division_guard_pred(f, at, &inst.args[1]).and_then(|(pred, _)| source.get(&Site::Term(pred))))
                .or_else(|| source.get(&Site::Term(at)))
                .and_then(|s| s.last()).map(|i| Pc::from(i.address));
            if let Some(p) = pc && !seen_pcs.insert(p) { continue; }
            sites.push((pc, at, ii, op_name, false));
        }
    }
    let key = |&(pc, at, ii, _, _): &(Option<Pc>, BlockId, usize, &'static str, bool)| (pc.is_none(), pc, at, ii);
    if sites.len() > cap {
        report.omitted_divisions += sites.len() - cap;
        sites.select_nth_unstable_by_key(cap, key);
        sites.truncate(cap);
    }
    sites.sort_unstable_by_key(key);
    sites
}

// Trap numbers are ISA-specific (e.g. 4 is a breakpoint on x86).
#[derive(Clone, Copy)]
enum Faults { None, Mips, X86 }

impl Faults {
    fn pure(self, b: &Block) -> bool {
        let Term::TrapExit(reason) = b.term else { return false };
        matches!((self, reason),
            (Self::Mips, ir_core::ast::TrapReason::Arch(4 | 5)) |
            (Self::X86, arch_x86::GP | arch_x86::SS))
            && b.insts.iter().all(|i| i.op == Op::Trap(reason))
    }
}

// A fault number alone is not evidence of a data access: e.g. x86 also
// raises #GP for a noncanonical jump target or a privileged instruction.
// Follow only guards from this very instruction (first byte, last byte,
// optional vector alignment), never a successor guest instruction.
fn memory_guard(f: &ir_core::ast::Function, source: &ir_core::provenance::Provenance,
    faults: Faults, mut at: BlockId) -> bool {
    let origin = |site| source.get(&site).and_then(|b| b.last()).map(|i| i.address);
    let Some(pc) = origin(Site::Term(at)) else { return false };
    for _ in 0..3 {
        let Term::BranchIf { yes, no, .. } = &f.blocks[at.0 as usize].term else { break };
        at = if faults.pure(&f.blocks[yes.block.0 as usize]) { no.block }
            else if faults.pure(&f.blocks[no.block.0 as usize]) { yes.block }
            else { break };
        if f.blocks[at.0 as usize].insts.iter().enumerate().any(|(i, inst)|
            matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_)) && origin(Site::Inst(at, i)) == Some(pc))
        {
            return true;
        }
        if origin(Site::Term(at)) != Some(pc) { break; }
    }
    false
}

fn ordered_branches(f: &ir_core::ast::Function, source: &ir_core::provenance::Provenance,
    cap: usize, faults: Faults, has_conditional: bool, report: &mut BranchReport) -> Vec<(Option<Pc>, BlockId)> {
    let mut sites: Vec<_> = f.blocks.iter().enumerate().filter_map(|(i, b)| {
        let Term::BranchIf { yes, no, .. } = &b.term else { return None; };
        let yes = &f.blocks[yes.block.0 as usize];
        let no = &f.blocks[no.block.0 as usize];
        // Marked guards are obligations in ordered_divisions, not skipped
        // faults. Also retain possible unmarked guards of partial operators.
        if marked_div0_op(yes).is_some() || marked_div0_op(no).is_some() { return None; }
        let at = BlockId(i as u32);
        if !matches!(faults, Faults::None) && memory_guard(f, source, faults, at)
            && !yes.insts.iter().chain(&no.insts).any(|i| matches!(i.op,
                Op::Binary(Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem)))
        {
            report.skipped_trap_guards += 1;
            return None;
        }
        let pc = source.get(&Site::Term(at)).and_then(|b| b.last()).map(|inst| Pc::from(inst.address));
        Some((pc, at))
    }).collect();
    // Unknown sites come after machine sites, with block ID breaking ties.
    let key = |&(pc, at): &(Option<Pc>, BlockId)| (pc.is_none(), pc, at);
    if sites.len() > cap {
        report.omitted_branches += sites.len() - cap;
        report.conditional_truncated |= has_conditional;
        sites.select_nth_unstable_by_key(cap, key);
        sites.truncate(cap);
    }
    sites.sort_unstable_by_key(key);
    sites
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let path = args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE)?;
    let mut image = image_bytes::Options::default();
    let (mut cache, mut mode, mut format) = (None, None, None);
    let (mut max_results, mut min_callers, mut min_majority, mut max_functions, mut max_ticks) = (None, None, None, None, None);
    let (mut max_oob_indices, mut site, mut index_range) = (None, None, None);
    let mut exclude_pointers = false;
    let (mut per_function_ticks, mut include_trap_guards, mut divisions_only) = (None, false, false);
    let mut functions = Vec::new();
    while let Some(flag) = args.next() {
        if image.take(&flag, &mut args)? { continue; }
        let mut next = || value(&flag, &mut args);
        let bad = |_| format!("invalid value for {flag}");
        let repeated = match flag.as_str() {
            "--outlier-callers" => mode.replace(Mode::OutlierCallers).is_some(),
            "--exclude-pointers" => std::mem::replace(&mut exclude_pointers, true),
            "--arithmetic-anomalies" => mode.replace(Mode::ArithmeticAnomalies).is_some(),
            "--rom-table-targets" => mode.replace(Mode::RomTableTargets).is_some(),
            "--blast-radius" => mode.replace(Mode::BlastRadius).is_some(),
            "--cache" => cache.replace(next()?).is_some(),
            "--format" => format.replace(match next()?.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("--format expects text or json".into()),
            }).is_some(),
            "--function" => { functions.push(next()?); continue; }
            "--limit" | "--witness-limit" | "--all-witnesses" =>
                return Err(format!("{flag} is a query option; audit uses --max-results N (1..={MAX_RESULTS})")),
            "--max-results" => max_results.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-callers" => min_callers.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-majority" => min_majority.replace(next()?.parse().map_err(|_| format!("invalid value for {flag}"))?).is_some(),
            "--max-functions" => max_functions.replace(next()?.parse().map_err(bad)?).is_some(),
            "--max-ticks" => max_ticks.replace(next()?.parse().map_err(bad)?).is_some(),
            "--per-function-ticks" => per_function_ticks.replace(next()?.parse().map_err(bad)?).is_some(),
            "--include-trap-guards" => std::mem::replace(&mut include_trap_guards, true),
            "--divisions-only" => std::mem::replace(&mut divisions_only, true),
            "--max-oob-indices" => max_oob_indices.replace(next()?.parse().map_err(bad)?).is_some(),
            "--site" => site.replace(next()?).is_some(),
            "--index-range" => index_range.replace(next()?).is_some(),
            _ => return Err(format!("unknown audit option {flag}")),
        };
        if repeated { return Err(format!("repeated or conflicting {flag}")); }
    }
    let request = Request { mode: mode.ok_or(USAGE)?, format: format.unwrap_or_default(), max_results,
        per_function_ticks, include_trap_guards, divisions_only,
        min_majority, min_callers, exclude_pointers, functions, max_functions, max_ticks, max_oob_indices, site, index_range };
    request.validate()?;
    if matches!(request.mode, Mode::OutlierCallers | Mode::BlastRadius) && image.is_set() {
        return Err("this audit mode uses only the index".into());
    }
    let mut session = crate::query::open(&path, cache.as_deref())?;
    match image.load()? {
        Some(image) => guest::with_image(&image, None, None, |bound| request.execute(&mut session, Some(bound), out)),
        None => request.execute(&mut session, None, out),
    }
}

#[test]
fn query_pc_selectors_round_trip_without_guessing_a_mode() -> Result<(), String> {
    let mut seed = 0xab05_e017_11cd_63b7u64;
    for i in 0..256 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let context = [0, 1, u32::MAX, seed as u32][i % 4];
        let pc = Pc(context, seed);
        let printed = pc.to_string();
        let selector = PcSelector::parse(&printed).expect("query PC");
        assert_eq!(selector.to_string(), printed);
        assert_eq!(selector.context, Some(context));
        assert_eq!(selector.resolve(7), pc);
        assert_eq!(crate::why::pc_selector(&printed), Some(selector));
        assert_eq!(parse_site_pc(&printed)?, selector);
        assert_eq!(parse_site_pc(&format!("{context}:{seed:#x}"))?, selector);
        let plain = parse_site_pc(&format!("{seed:#x}"))?;
        assert_eq!(plain.context, None);
        assert_eq!(plain.resolve(7), Pc(7, seed));
        assert_eq!(selector.arm(), selector);
        assert_eq!(plain.arm().resolve(7), Pc(if seed & 1 == 0 { 7 } else { arch_gba::THUMB.0 }, seed & !1));
        let short = PcSelector { pc: seed & 0xffff_ffff, context: Some(context) };
        let extended = short.mips()?;
        assert_eq!(extended.resolve(7), Pc(context, seed as i32 as i64 as u64));
        assert_eq!(extended.mips()?, extended);
    }
    assert!(parse_site_pc("0x180000000/ctx0")?.mips().is_err());
    for bad in ["0x1000/ctx+1", "0x1000/ctx", "0x1000/ctx-1", "0x1000/ctx4294967296", "0x1000/ctx1/ctx0"] {
        assert!(parse_site_pc(bad).is_err());
        assert!(crate::why::pc_selector(bad).is_none());
        assert!(PcSelector::function(bad).is_err());
        assert!(PcSelector::function(&format!("callee@{bad}")).is_err());
    }
    assert!(parse_site_pc("0x08000101/ctx0")?.instruction("gba").is_err());
    assert_eq!(parse_site_pc("0x08000101")?.instruction("gba")?, parse_site_pc("0x08000100/ctx1")?);
    Ok(())
}

#[cfg(test)]
#[test]
fn branch_allowance_prefers_machine_order_to_link_order() {
    use ir_core::{ast::ContextId, provenance::{Provenance, SourceInst}};
    let mut f = ir_core::text::parse("fn @f(%x:bv1) -> () { entry: br_if %x, yes, no\n yes: ret\n no: ret }").expect("branch");
    f.blocks = vec![f.blocks[0].clone(); 18];
    let mut source = Provenance::new();
    for i in 0..18 {
        let address = Address { context: ContextId(u32::from(i == 0)), pc: if i == 0 { 0 } else { (18 - i) as u64 / 2 } };
        source.insert(Site::Term(BlockId(i)), [SourceInst { address, bytes: Box::default() }].into());
    }
    let mut report = BranchReport::default();
    let sites = ordered_branches(&f, &source, 16, Faults::Mips, true, &mut report);
    assert_eq!(report.omitted_branches, 2);
    assert!(report.conditional_truncated);
    assert_eq!(sites.iter().map(|(_, b)| b.0).collect::<Vec<_>>(),
        [17,15,16,13,14,11,12,9,10,7,8,5,6,3,4,1]);
}

#[test]
fn marked_zero_divisor_is_not_a_skipped_guard() -> Result<(), String> {
    let source = ir_core::provenance::Provenance::new();
    let mut f = ir_core::text::parse("fn @f(%x:bv1) -> () {
        entry: br_if %x, fault, normal
        fault: trap_exit[4]
        normal: ret }")?;
    f.blocks[1].insts.push(Inst {
        results: vec![Binding { id: ValueId(1), width: Width::B8 }],
        op: Op::ReadInput(AUDIT_DIV0_UDIV, Width::B8),
        args: vec![],
    });
    let mut report = BranchReport::default();
    assert!(ordered_branches(&f, &source, 16, Faults::Mips, false, &mut report).is_empty());
    assert_eq!(report.skipped_trap_guards, 0);
    assert_eq!(ordered_divisions(&f, &source, 16, &mut report), [(None, BlockId(1), 0, "udiv", true)]);
    Ok(())
}

#[test]
fn call_limited_sweep_reports_its_stop_even_with_ticks_left() {
    let mut report = BranchReport { max_ticks: 2_000_000, max_calls: call_limit(128), ..Default::default() };
    for _ in 0..128 { report.charge(16, 100); }
    assert!(report.budget_exhausted && report.calls_exhausted && !report.ticks_exhausted);
    assert_eq!(report.sat_calls, report.max_calls);
    assert!(report.max_calls > Limits::default().max_calls);
}

#[test]
fn budget_interruptions_are_not_completed_obligations() -> Result<(), String> {
    use ir_sat::path::{Budget, Unknown};
    let mut report = BranchReport::default();
    let budget = SolverBudget::new(1, 4);
    report.division(&budget, false, |_| Ok(Verdict::Unknown(Unknown::Budget(Budget::Ticks))))?;
    report.branch(&budget, false, false, |_| Ok(prune::Constancy::Interrupted(Budget::Calls)))?;
    report.branch(&SolverBudget::new(0, 1000), true, false, |_| panic!("no calls left"))?;
    assert_eq!((report.checked_divisions, report.checked_branches), (0, 0));
    assert_eq!((report.omitted_divisions, report.omitted_branches), (1, 2));
    assert!(report.conditional_truncated);
    Ok(())
}

#[test]
fn noncanonical_jump_target_is_not_a_memory_guard() -> Result<(), String> {
    let f = ir_core::text::parse("fn @f(%x:bv1) -> () {
        entry: br_if %x, bad_target, fallthrough
        bad_target: trap_exit[2]
        fallthrough: indirect_jump 0:bv32, 4096:bv64 }")?;
    let mut report = BranchReport::default();
    let mut source = ir_core::provenance::Provenance::new();
    let bundle: ir_core::provenance::Bundle = [ir_core::provenance::SourceInst {
        address: Address::from(Pc(0, 4094)), bytes: Box::default(),
    }].into();
    for i in 0..3 { source.insert(Site::Term(BlockId(i)), bundle.clone()); }
    assert_eq!(ordered_branches(&f, &source, 16, Faults::X86, false, &mut report).len(), 1);
    assert_eq!(report.skipped_trap_guards, 0);
    Ok(())
}

#[test]
fn only_pure_memory_fault_arms_are_filtered() -> Result<(), String> {
    let mut source = ir_core::provenance::Provenance::new();
    let bundle: ir_core::provenance::Bundle = [ir_core::provenance::SourceInst {
        address: Address::from(Pc(0, 4096)), bytes: Box::default(),
    }].into();
    source.insert(Site::Term(BlockId(0)), bundle.clone());
    source.insert(Site::Inst(BlockId(2), 0), bundle);
    for (before, normal, skipped) in [
        ("", "", true),
        ("write_reg[1, bv8] 1:bv8", "", false),
        ("write_mem[bv8, le, align=1] 16:bv32, 1:bv8", "", false),
        ("", "%q:bv8 = urem 3:bv8, %x", false),
    ] {
        let f = ir_core::text::parse(&format!("fn @f(%x:bv8) -> () {{
            entry: %z:bv1 = eq %x, 0:bv8
            br_if %z, fault, normal
            fault: {before}
            trap_exit[4]
            normal: %load:bv32 = read_mem[bv32, le, align=4] 16:bv32
            {normal}
            ret }}"))?;
        let mut report = BranchReport::default();
        assert_eq!(ordered_branches(&f, &source, 16, Faults::Mips, false, &mut report).is_empty(), skipped);
        assert_eq!(report.skipped_trap_guards, usize::from(skipped));
        assert_eq!(ordered_branches(&f, &source, 16, Faults::None, false, &mut report).len(), 1);
        assert_eq!(ordered_branches(&f, &source, 16, Faults::X86, false, &mut report).len(), 1);
    }
    Ok(())
}
