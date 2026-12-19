//! Inline IR tools; only evaluation can use the bound image.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::{eval, format::IrFormat, opt, standalone};
use super::{ToolContext, ToolResult, invalid, parse, write_optimization};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OptIr {
    ir: String,
    #[serde(default)]
    format: IrFormat,
    #[serde(default)]
    specialize: bool,
    #[serde(default)]
    simplify: bool,
    #[serde(default)]
    cse: bool,
    #[serde(default)]
    saturate: bool,
    #[serde(default)]
    probe: bool,
    #[serde(default)]
    smt_prune: bool,
    #[serde(default)]
    validate: bool,
}

pub(super) fn compare_functions(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { out, .. } = context;
    let request: crate::compare::Inline = parse(arguments)?;
    request.write(out).map_err(invalid)?;
    Ok(Ok(()))
}

pub(super) fn opt_ir(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { out, query_error, .. } = context;
    let OptIr { ir, format, specialize, simplify, cse, saturate, probe, smt_prune, validate } = parse(arguments)?;
    let (function, _) = standalone::inline(&ir).map_err(invalid)?;
    Ok(opt::optimize(function, opt::Passes { specialize, simplify, cse, saturate, probe, smt_prune }, validate)
        .and_then(|optimized| write_optimization(optimized, out, format, query_error)))
}

pub(super) fn eval_ir(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { bound, out, .. } = context;
    let image = bound.map(|bound| bound.image);
    let request: eval::standalone_eval::IrRequest = parse(arguments)?;
    let (report, format) = request.run(image).map_err(invalid)?;
    Ok(if format == Format::Json { eval::write_json(out, &report) }
    else { eval::write_text(out, &report).map_err(|e| e.to_string()) })
}
