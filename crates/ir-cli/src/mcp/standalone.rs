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


pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { bound, out, query_error, .. } = context;
    let image = bound.map(|bound| bound.image);
    Ok(match name {
        "compare_functions" => {
            let request: crate::compare::Inline = parse(arguments)?;
            request.write(out).map_err(invalid)?;
            Ok(())
        }
        "opt_ir" => {
            let OptIr { ir, format, specialize, simplify, cse, saturate, probe, smt_prune, validate } = parse(arguments)?;
            let (function, _) = standalone::inline(&ir).map_err(invalid)?;
            opt::optimize(function, opt::Passes { specialize, simplify, cse, saturate, probe, smt_prune }, validate)
                .and_then(|optimized| write_optimization(optimized, out, format, query_error))
        }
        "eval_ir" => {
            let request: eval::standalone_eval::IrRequest = parse(arguments)?;
            let (report, format) = request.run(image).map_err(invalid)?;
            if format == Format::Json { eval::write_json(out, &report) }
            else { eval::write_text(out, &report).map_err(|e| e.to_string()) }
        }
        _ => unreachable!("statically dispatched tool"),
    })
}
