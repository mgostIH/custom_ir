//! Analysis explanation tool (`explain_why`).
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::{check::BoundOptions, why};
use super::{ToolContext, ToolResult, invalid, parse, present_string, selector};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Why {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    kind: String,
    #[serde(default, deserialize_with = "present_string")]
    site: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    value: Option<String>,
    #[serde(default)]
    format: Format,
    #[serde(default)]
    ram: bool,
    #[serde(default)]
    private_stack: bool,
    #[serde(default)]
    assume_aligned_loads: bool,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    synthesize: bool,
    #[serde(default)]
    verify: bool,
}

pub(super) fn explain_why(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, trace, out, index_metadata, .. } = context;
    let Why { target, kind, site, value, format, ram, private_stack, synthesize, verify,
        assume_aligned_loads: aligned, assume_default_mxcsr: mxcsr } = parse(arguments)?;
    if let Some(target) = &target {
        selector(target)?;
        why::validate_target(target).map_err(invalid)?;
    }
    if let Some(site) = &site { selector(site)?; }
    if let Some(value) = &value { selector(value)?; }
    let request = why::Request { kind: why::Kind::parse(&kind).map_err(invalid)?,
        site: site.as_deref(), value: value.as_deref(), verify };
    if verify && trace.is_none() { return Err(invalid("verify requires --trace FILE at MCP startup")); }
    if synthesize && request.value.is_none() { return Err(invalid("synthesize requires SMT bounds; set kind to smt_proof and supply site and value")); }
    request.validate().map_err(invalid)?;
    if target.is_none() && !(matches!(request.kind, why::Kind::IndirectSite)
        && request.site.and_then(why::pc_selector).is_some()) {
        return Err(invalid("supply target or selector; only indirect_site with site set to 0xPC[/ctxN] can omit the function"));
    }
    let settings = BoundOptions { private_stack, ordinary_ram: ram, aligned, mxcsr, synthesize, ..BoundOptions::default() };
    let result = if matches!(request.kind, why::Kind::IndirectSite) && bound.is_none() {
        if active.as_ref().is_some_and(|a| !a.is_bound()) {
            *index_metadata = false;
        }
        active.as_mut().ok_or_else(|| "indirect_site requires --index FILE at MCP startup".to_owned())
            .and_then(|active| active.with_bound_session(|session| {
                let report = why::indirect::report(session, target.as_deref(),
                    request.site.expect("validated site"), trace.map(|t| t.trace), verify)?;
                why::write(out, report, format, Some(session))
            })?)
    } else {
        let index_dependent = matches!(request.kind, why::Kind::IndirectSite);
        bound.ok_or_else(|| "no guest image was bound at MCP startup".into())
            .and_then(|bound| {
                let is_bound = active.as_ref().is_some_and(super::Active::is_bound);
                if active.as_ref().is_some_and(|a| !a.is_bound()) {
                    *index_metadata = false;
                }
                if is_bound || (index_dependent && active.is_some()) {
                    active.as_mut().expect("active index").with_bound_session(|session| {
                        let report = why::bound(bound, Some(session), target.as_deref().map(Into::into), request, settings,
                            trace.map(|t| t.trace))?;
                        why::write(out, report, format, Some(session))
                    })?
                } else {
                    let report = why::bound(bound, None, target.as_deref().map(Into::into), request, settings,
                        trace.map(|t| t.trace))?;
                    why::write(out, report, format, None)
                }
            })
    };
    Ok(result)
}
