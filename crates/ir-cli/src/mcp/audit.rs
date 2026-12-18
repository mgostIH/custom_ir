//! Index and trace audit tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{audit, format::TextFormat as Format};
use super::{ToolContext, ToolResult, invalid, parse, selector, with_active};

pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, trace, cap, query_error, .. } = context;
    Ok(match name {
        "trace_diff" => {
            let request: crate::trace_diff::Inline = parse(arguments)?;
            request.validate().map_err(invalid)?;
            request.write(active.as_mut().map(|a| &mut a.session), *cap, out)
        }
        "trace_audit" => {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct TraceAudit { #[serde(default)] format: Format }
            let request: TraceAudit = parse(arguments)?;
            with_active(active, |active| {
                let trace = (*trace).ok_or("trace_audit requires a startup trace")?;
                *query_error = !crate::trace_audit::write(active.session.report_snapshot()?, trace.trace,
                    request.format == Format::Json, out)?;
                Ok(())
            })
        }
        "audit" => {
            let request: audit::Request = parse(arguments)?;
            request.validate().map_err(invalid)?;
            for target in &request.functions { selector(target)?; }
            with_active(active, |active| request.execute(&mut active.session, *bound, out))
        }
        _ => unreachable!("statically dispatched tool"),
    })
}
