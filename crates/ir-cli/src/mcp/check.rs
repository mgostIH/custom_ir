//! Check requests and their proof budgets.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::{check::BoundOptions, standalone};
use super::{InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_string, selector};

pub(super) const MAX_INLINE_DEPTH: usize = 2;
pub(super) const MAX_CHECK_STEPS: usize = crate::check::DEFAULT_REPLAY_STEPS;

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Check {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    ir: Option<String>,
    query: String,
    #[serde(default, deserialize_with = "present_string")]
    block: Option<String>,
    emit_seed: bool,
    use_caller_ranges: bool,
    max_steps: usize,
    max_blocks: usize,
    max_ops: usize,
    max_gates: usize,
    max_calls: usize,
    max_ticks: u64,
    max_table_bytes: usize,
    inline_depth: usize,
    format: Format,
    require_reachable: bool,
    synthesize: bool,
    private_stack: bool,
    ram: bool,
    assume_aligned_loads: bool,
    assume_default_mxcsr: bool,
}

impl Default for Check {
    fn default() -> Self {
        let limits = ir_sat::path::Limits::default();
        Self { target: None, ir: None, query: String::new(), block: None, emit_seed: false, use_caller_ranges:false, max_steps: MAX_CHECK_STEPS, max_blocks: limits.max_blocks,
            max_ops: limits.max_ops, max_gates: limits.max_gates, max_calls: limits.max_calls, max_ticks: limits.max_ticks,
            max_table_bytes: limits.max_table_cells, inline_depth: 0, private_stack: false, ram: false,
            assume_aligned_loads: false, assume_default_mxcsr: false, format: Format::Json, require_reachable: false, synthesize: false }
    }
}

impl Check {
    fn options(&self) -> Result<BoundOptions, InvalidParams> {
        if !(1..=MAX_CHECK_STEPS).contains(&self.max_steps) {
            return Err(invalid(format!("max_steps must be in 1..={MAX_CHECK_STEPS}")));
        }
        if self.inline_depth > MAX_INLINE_DEPTH { return Err(invalid(format!("inline_depth must be at most {MAX_INLINE_DEPTH}"))); }
        let limits = bounded_proof_limits(ir_sat::path::Limits {
            max_blocks: self.max_blocks, max_ops: self.max_ops, max_gates: self.max_gates,
            max_calls: self.max_calls, max_ticks: self.max_ticks, max_table_cells: self.max_table_bytes,
        })?;
        Ok(BoundOptions {
            limits,
            replay_steps: self.max_steps,
            inline_depth: self.inline_depth, private_stack: self.private_stack, ordinary_ram: self.ram,
            aligned: self.assume_aligned_loads, mxcsr: self.assume_default_mxcsr,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            emit_seed: self.emit_seed,
        })
    }
}

pub(super) fn bounded_proof_limits(limits: ir_sat::path::Limits) -> Result<ir_sat::path::Limits, InvalidParams> {
    let caps = ir_sat::path::Limits::default();
    for (name, requested, cap) in [
        ("max_blocks", limits.max_blocks, caps.max_blocks), ("max_ops", limits.max_ops, caps.max_ops),
        ("max_gates", limits.max_gates, caps.max_gates), ("max_calls", limits.max_calls, caps.max_calls),
        ("max_table_bytes", limits.max_table_cells, caps.max_table_cells),
    ] {
        if !(1..=cap).contains(&requested) { return Err(invalid(format!("{name} must be in 1..={cap}"))); }
    }
    if !(1..=caps.max_ticks).contains(&limits.max_ticks) {
        return Err(invalid(format!("max_ticks must be in 1..={}", caps.max_ticks)));
    }
    Ok(limits)
}


pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, project, out, index_metadata, query_error, .. } = context;
    Ok(match name {
        "check_reach" | "check_bounds" | "check_assert" | "check_depends_on" => {
            if name == "check_depends_on" && arguments.get("synthesize").is_some() {
                return Err(invalid("synthesis requires check_assert, check_bounds or check_reach"));
            }
            if name != "check_reach" && arguments.get("emit_seed").is_some() {
                return Err(invalid("emit_seed requires check_reach"));
            }
            if let Some(value) = arguments.get("use_caller_ranges")
                && (!matches!(name,"check_reach" | "check_bounds") || value == true && arguments.get("ir").is_some()) {
                return Err(invalid("caller ranges require image-backed check_reach or check_bounds"));
            }
            let request: Check = parse(arguments)?;
            if request.emit_seed && (request.ir.is_some() || request.format != Format::Json) {
                return Err(invalid("emit_seed requires an image-backed JSON check_reach"));
            }
            if request.emit_seed && project.is_some() {
                return Err(invalid("emit_seed requires an image without project overrides"));
            }
            selector(&request.query)?;
            let settings = request.options()?;
            let flag = match name {
                "check_reach" => "--reach",
                "check_bounds" => "--bounds",
                "check_assert" => "--assert",
                _ => "--depends-on",
            };
            let full;
            let query = if let Some(block) = &request.block {
                selector(block)?;
                if flag == "--reach" || block.contains(':') { return Err(invalid("use query alone for reach, or a single block selector")); }
                full = format!("{block}:{}", request.query);
                &full
            } else { &request.query };
            let status = if let Some(ir) = request.ir {
                *index_metadata = false;
                if request.target.is_some() || settings.private_stack || settings.mxcsr || settings.aligned || settings.inline_depth != 0 {
                    return Err(invalid("inline IR cannot be combined with a function selector or guest contract flags"));
                }
                let parsed = standalone::inline(&ir).map_err(invalid)?;
                crate::check::check_inline(out, parsed, flag, query, settings, request.format)
            } else {
                let target = function_target(request.target)?;
                bound.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|bound| {
                    let index = if request.use_caller_ranges {
                        Some(active.as_mut().ok_or("no active index; use --index at startup")?.session.report_snapshot()?)
                    } else { None };
                    bound.check(out, target.as_str().into(), (flag, query), settings, request.format, index)
                })
            };
            match status {
                Ok(crate::check::ReportStatus::Verdict(_)) => Ok(()),
                Ok(crate::check::ReportStatus::QueryError(_)) if request.format == Format::Json => {
                    *query_error = true;
                    Ok(())
                }
                Ok(crate::check::ReportStatus::QueryError(reason)) | Err(reason) => {
                    *query_error = true;
                    crate::check::write_analysis_error(out, request.format, &reason)
                }
            }
        }
        _ => unreachable!("statically dispatched tool"),
    })
}
