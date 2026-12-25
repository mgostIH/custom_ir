//! Index and trace audit tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{audit, format::TextFormat as Format};
use super::{ToolContext, ToolResult, invalid, parse, selector};

pub(super) fn trace_diff(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, cap, .. } = context;
    let request: crate::trace_diff::Inline = parse(arguments)?;
    request.validate().map_err(invalid)?;
    let result = match active.as_mut() {
        Some(active) => active.with_bound_session(|session| request.write(Some(session), *cap, out)).unwrap_or_else(Err),
        None => request.write(None, *cap, out),
    };
    Ok(result)
}

pub(super) fn trace_audit(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, trace, query_error, spec, .. } = context;
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct TraceAudit { #[serde(default)] format: Format }
    let request: TraceAudit = parse(arguments)?;
    Ok(spec.with_index(active, |active| {
        let trace = (*trace).ok_or("trace_audit requires --trace FILE alongside --index at MCP startup")?;
        *query_error = !crate::trace_audit::write(active.report_snapshot()?, trace.trace,
            request.format == Format::Json, out)?;
        Ok(())
    }))
}

pub(super) fn audit(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, spec, .. } = context;
    let request: audit::AuditRequest = parse(arguments)?;
    request.validate().map_err(invalid)?;
    for target in &request.functions { selector(target)?; }
    Ok(spec.with_index(active, |active| active.with_bound_session(|session| request.execute(session, *bound, out))?))
}
