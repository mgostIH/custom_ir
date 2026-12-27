//! Unified `check` tool: property checks and x86-64 CPUID/XGETBV `isa_safety`.
use std::io::Write;

use ir_image::ImageBytes;
use ir_sdk::check::{IsaCheckOptions, check_isa_safety_image};
use serde::Deserialize;
use serde_json::Value;

use super::{InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_string, selector};
use crate::check::{
    self, BoundImage, BoundOptions, CallerSource, CheckConfig, CheckKind, CheckMode, CheckRequest,
    DEFAULT_REPLAY_STEPS, ProofPolicy, ReportStatus, SeedOutput, validate_limits,
};
use crate::{format::TextFormat as Format, inspect::executable, standalone};

pub(super) fn check(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Some(obj) = arguments.as_object_mut() else {
        return Err(invalid("expected an object"));
    };
    let kind = obj.remove("kind")
        .and_then(|v| v.as_str().map(str::to_owned))
        .ok_or_else(|| invalid("check requires a string kind"))?;
    match kind.as_str() {
        "isa_safety" => run_isa_safety(arguments, context),
        "reach" => { reject_emit_ir(obj)?; run(CheckKind::Reach, arguments, context) }
        "bounds" => { reject_emit_ir(obj)?; run(CheckKind::Bounds, arguments, context) }
        "assert" => { reject_emit_ir(obj)?; run(CheckKind::Assert, arguments, context) }
        "depends_on" => { reject_emit_ir(obj)?; run(CheckKind::DependsOn, arguments, context) }
        "sink" => { reject_emit_ir(obj)?; run(CheckKind::Sink, arguments, context) }
        other => Err(invalid(format!(
            "unknown check kind {other:?}; expected reach, bounds, assert, depends_on, sink, or isa_safety"
        ))),
    }
}

fn reject_emit_ir(obj: &serde_json::Map<String, Value>) -> Result<(), InvalidParams> {
    if obj.contains_key("emit_ir") {
        return Err(invalid("emit_ir is only supported with kind='isa_safety'"));
    }
    Ok(())
}

fn run_isa_safety(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(default, deny_unknown_fields)]
    struct IsaArgs {
        #[serde(default, alias = "selector", deserialize_with = "present_string")]
        target: Option<String>,
        #[serde(default, deserialize_with = "present_string")]
        ir: Option<String>,
        format: Format,
        emit_ir: bool,
        max_steps: usize,
        max_blocks: usize,
        max_ops: usize,
        max_gates: usize,
        max_calls: usize,
        max_ticks: u64,
        max_table_bytes: usize,
    }
    impl Default for IsaArgs {
        fn default() -> Self {
            let d = IsaCheckOptions::default();
            Self {
                target: None,
                ir: None,
                format: Format::Json,
                emit_ir: false,
                max_steps: d.replay_steps,
                max_blocks: d.limits.max_blocks,
                max_ops: d.limits.max_ops,
                max_gates: d.limits.max_gates,
                max_calls: d.limits.max_calls,
                max_ticks: d.limits.max_ticks,
                max_table_bytes: d.limits.max_table_cells,
            }
        }
    }
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let args: IsaArgs = parse(arguments)?;
    if args.ir.is_some() {
        return Err(invalid("isa_safety does not accept inline ir; supply target or selector against an x86-64 image"));
    }
    let target = function_target(args.target)?;
    let opts = IsaCheckOptions {
        limits: ir_sat::path::Limits {
            max_blocks: args.max_blocks,
            max_ops: args.max_ops,
            max_gates: args.max_gates,
            max_calls: args.max_calls,
            max_ticks: args.max_ticks,
            max_table_cells: args.max_table_bytes,
        },
        replay_steps: args.max_steps,
    };
    validate_limits(opts.limits, ProofPolicy::Bounded).map_err(invalid)?;
    let Some(bound) = context.bound else {
        return Ok(Err("no guest image was bound at MCP startup".into()));
    };
    let image = if let Some(raw_rev) = rev_id.as_deref()
        && let Some(stored) = match context.revisions.resolve(raw_rev) {
            Ok(s) => s,
            Err(msg) => return Ok(Err(msg)),
        }
    {
        context.index_metadata = false;
        let note = super::patch::index_unavailable_note(context.active.as_ref(), &stored.meta);
        context.patch_meta = Some(stored.meta.json(note.as_deref()));
        &stored.image
    } else {
        bound.image
    };
    let entry_res = (|| -> Result<ir_core::provenance::Address, String> {
        let is_hex = target.starts_with("0x") || target.starts_with("0X");
        match image.bytes() {
            ImageBytes::Elf(elf) => {
                if is_hex {
                    let sel = ir_index::overlay::PcSelector::parse(&target)
                        .ok_or_else(|| format!("invalid PC {target:?}"))?;
                    let site = ir_index::GuestSite::resolve(image.abi(), sel)?;
                    executable::code_entry(site.code(), |pc| elf.code_end(pc))
                } else {
                    ir_sdk::inspect::elf_symbol(elf, &target).map_err(|e| e.to_string())
                }
            }
            ImageBytes::Pe(pe) => {
                if is_hex {
                    let sel = ir_index::overlay::PcSelector::parse(&target)
                        .ok_or_else(|| format!("invalid PC {target:?}"))?;
                    let site = ir_index::GuestSite::resolve(image.abi(), sel)?;
                    executable::code_entry(site.code(), |pc| pe.code_end(pc))
                } else {
                    ir_sdk::inspect::pe_symbol(pe, &target).map_err(|e| e.to_string())
                }
            }
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                Err("isa_safety requires an x86-64 ELF or PE image".into())
            }
        }
    })();
    let entry = match entry_res {
        Ok(addr) => addr,
        Err(msg) => return Ok(Err(msg)),
    };
    let verdict = match check_isa_safety_image(image, entry, opts, args.emit_ir) {
        Ok(v) => v,
        Err(e) => return Ok(Err(e.to_string())),
    };
    let r = verdict.report();
    let write_res = match args.format {
        Format::Json => serde_json::to_writer(&mut context.out, r)
            .and_then(|()| context.out.write_all(b"\n").map_err(serde_json::Error::io))
            .map_err(|e| e.to_string()),
        Format::Text => writeln!(
            context.out,
            "ISA-feature dispatch safety: {} ({})\nEntry: {} ({} blocks)\nSites: {} covered, {} guarded, {} reachable guarded, {} vacuous guarded\nViolations: {}\nSolver work: {} call(s), {} tick(s)",
            r.verdict.as_str().to_uppercase(),
            r.label,
            r.entry_pc,
            r.blocks,
            r.covered_sites.len(),
            r.guarded_sites,
            r.reachable_guarded_sites,
            r.vacuous_guarded_sites,
            r.violations.len(),
            r.solver_calls,
            r.solver_ticks,
        ).map_err(|e| e.to_string()),
    };
    Ok(write_res)
}

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Check {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    ir: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    query: Option<String>,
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
        Self {
            target: None,
            ir: None,
            query: None,
            block: None,
            emit_seed: false,
            use_caller_ranges: false,
            max_steps: DEFAULT_REPLAY_STEPS,
            max_blocks: limits.max_blocks,
            max_ops: limits.max_ops,
            max_gates: limits.max_gates,
            max_calls: limits.max_calls,
            max_ticks: limits.max_ticks,
            max_table_bytes: limits.max_table_cells,
            inline_depth: 0,
            private_stack: false,
            ram: false,
            assume_aligned_loads: false,
            assume_default_mxcsr: false,
            format: Format::Json,
            require_reachable: false,
            synthesize: false,
        }
    }
}

impl Check {
    fn options(&self) -> BoundOptions {
        BoundOptions {
            limits: ir_sat::path::Limits {
                max_blocks: self.max_blocks,
                max_ops: self.max_ops,
                max_gates: self.max_gates,
                max_calls: self.max_calls,
                max_ticks: self.max_ticks,
                max_table_cells: self.max_table_bytes,
            },
            replay_steps: self.max_steps,
            inline_depth: self.inline_depth,
            private_stack: self.private_stack,
            ordinary_ram: self.ram,
            aligned: self.assume_aligned_loads,
            mxcsr: self.assume_default_mxcsr,
            include_exceptions: false,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
        }
    }
}

fn wire_fields(kind: CheckKind, arguments: &Value) -> Result<(), InvalidParams> {
    for (field, supported) in [
        ("synthesize", matches!(kind, CheckKind::Reach | CheckKind::Bounds | CheckKind::Assert)),
        ("emit_seed", matches!(kind, CheckKind::Reach)),
        ("use_caller_ranges", matches!(kind, CheckKind::Reach | CheckKind::Bounds)),
    ] {
        if !supported && arguments.get(field).is_some() {
            return Err(invalid(format!("{field} is not a field of this check kind")));
        }
    }
    Ok(())
}

fn run(kind: CheckKind, mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    wire_fields(kind, &arguments)?;
    let mut wire: Check = parse(arguments)?;
    let query_text = wire.query.as_deref().ok_or_else(|| invalid("missing required field 'query'"))?;
    selector(query_text)?;
    if let Some(block) = &wire.block {
        selector(block)?;
        if matches!(kind, CheckKind::Reach | CheckKind::Sink) || block.contains(':') {
            return Err(invalid("use query alone for reach/sink, or a single block selector"));
        }
    }
    let source = if let Some(ir) = wire.ir.as_deref() {
        if rev_id.is_some() {
            return Err(invalid("revision_id does not apply to inline IR"));
        }
        context.index_metadata = false;
        if wire.target.is_some() {
            return Err(invalid("inline IR cannot be combined with a function selector"));
        }
        Source::Inline(ir)
    } else {
        Source::Image(function_target(wire.target.take())?)
    };
    let modified = context.project.is_some() || context.bound.is_some_and(BoundImage::has_overrides);
    let mode = match source {
        Source::Inline(_) => CheckMode::Inline,
        Source::Image(_) => CheckMode::Image { modified },
    };
    let config = CheckConfig {
        settings: wire.options(),
        format: wire.format,
        seed: wire.emit_seed.then_some(SeedOutput::Inline),
        use_caller_ranges: wire.use_caller_ranges,
        emit_ir: false,
        telemetry: None,
    };
    if rev_id.as_deref().is_some_and(|id| id != "base") {
        context.index_metadata = false;
    }
    config.validate(mode, ProofPolicy::Bounded, std::iter::once(kind)).map_err(invalid)?;
    let query = match kind.parse(wire.block.as_deref(), query_text) {
        Ok(query) => query,
        Err(reason) => return Ok(render_status(context, wire.format, Err(reason.into()))),
    };
    let request = CheckRequest { queries: std::slice::from_ref(&query), config };
    let status = match source {
        Source::Inline(ir) => {
            let request = request.validate_inline(ProofPolicy::Bounded).map_err(invalid)?;
            check::check_inline(&mut context.out, standalone::inline(ir).map_err(invalid)?, request).map_err(Into::into)
        }
        Source::Image(target) => check_image(context, &target, request, rev_id.as_deref()),
    };
    Ok(render_status(context, wire.format, status))
}

enum Source<'a> {
    Inline(&'a str),
    Image(String),
}

fn check_image(
    context: &mut ToolContext<'_, '_, '_>,
    target: &str,
    request: CheckRequest<'_>,
    rev_id: Option<&str>,
) -> Result<ReportStatus, check::AnalysisError> {
    let _bound = context.bound.ok_or("no guest image was bound at MCP startup")?;
    let use_caller_ranges = request.config.use_caller_ranges;
    if let Some(raw_rev) = rev_id
        && let Some(stored) = context.revisions.resolve(raw_rev)?
    {
        context.index_metadata = false;
        if use_caller_ranges {
            return Err(stored.meta.unavailable_note("base").into());
        }
        let note = super::patch::index_unavailable_note(context.active.as_ref(), &stored.meta);
        context.patch_meta = Some(stored.meta.json(note.as_deref()));
        let patched_bound = BoundImage {
            image: &stored.image,
            cartridge: None,
            receipts: None,
            project_data: None,
        };
        let request = request.validate_image(&patched_bound, ProofPolicy::Bounded)?;
        return BoundImage::check(&mut context.out, target.into(), request, None);
    }
    let bound = context.bound.ok_or("no guest image was bound at MCP startup")?;
    let request = request.validate_image(bound, ProofPolicy::Bounded)?;
    let callers = if use_caller_ranges {
        let active = context.active.as_mut().ok_or("no active index; use --index at startup")?;
        Some(CallerSource::Bound(active.report_snapshot()?))
    } else {
        None
    };
    BoundImage::check(&mut context.out, target.into(), request, callers)
}

fn render_status(
    context: &mut ToolContext<'_, '_, '_>,
    format: Format,
    status: Result<ReportStatus, check::AnalysisError>,
) -> Result<(), String> {
    match status {
        Ok(ReportStatus::Verdict(..)) => Ok(()),
        Ok(ReportStatus::QueryError(_)) if format == Format::Json => {
            context.query_error = true;
            Ok(())
        }
        Ok(ReportStatus::QueryError(reason)) => render_status(context, format, Err(reason.into())),
        Err(reason) => {
            context.query_error = true;
            check::write_analysis_error(&mut context.out, format, &reason)
        }
    }
}
