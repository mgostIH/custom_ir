//! Observation challenges and analysis explanations.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::{challenge, check::BoundOptions, why};
use crate::check::{ProofPolicy, validate_limits};
use super::{InvalidParams, ToolContext, ToolResult, invalid, parse, present_number, present_string, selector};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Challenge {
    #[serde(alias = "selector")]
    target: String,
    observation: challenge::Observation,
    #[serde(default)]
    require_reachable: bool,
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
    #[serde(default, deserialize_with = "present_number")]
    max_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_ops: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_gates: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_calls: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_ticks: Option<u64>,
    #[serde(default, deserialize_with = "present_number")]
    max_table_bytes: Option<usize>,
}

impl Challenge {
    fn limits(&self) -> Result<ir_sat::path::Limits, InvalidParams> {
        let defaults = ir_sat::path::Limits::default();
        let limits = ir_sat::path::Limits {
            max_blocks: self.max_blocks.unwrap_or(defaults.max_blocks),
            max_ops: self.max_ops.unwrap_or(defaults.max_ops),
            max_gates: self.max_gates.unwrap_or(defaults.max_gates),
            max_calls: self.max_calls.unwrap_or(defaults.max_calls),
            max_ticks: self.max_ticks.unwrap_or(defaults.max_ticks),
            max_table_cells: self.max_table_bytes.unwrap_or(defaults.max_table_cells),
        };
        validate_limits(limits, ProofPolicy::Bounded).map_err(invalid)?;
        Ok(limits)
    }
}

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

pub(super) fn challenge_observation(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { bound, trace, overlay, out, spec, .. } = context;
    let request: Challenge = parse(arguments)?;
    let limits = request.limits()?;
    let Challenge { target, observation, require_reachable, format, ram, private_stack,
        assume_aligned_loads: aligned, assume_default_mxcsr: mxcsr, .. } = request;
    selector(&target)?;
    let request = challenge::Request { observation, require_reachable };
    request.validate().map_err(invalid)?;
    let settings = BoundOptions { limits, private_stack, ordinary_ram: ram, aligned, mxcsr, ..BoundOptions::default() };
    let evidence = challenge::Evidence {
        trace: trace.map(|t| t.trace),
        overlay: overlay.value.as_ref(),
        hypotheses: &overlay.hypotheses,
    };
    Ok(spec.target(*bound).map_err(str::to_owned)
        .and_then(|bound| challenge::bound(bound, target.as_str().into(), request, evidence, settings))
        .and_then(|report| report.write(out, format == Format::Json).map(|_| ())))
}

pub(super) fn explain_why(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, trace, out, .. } = context;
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
        active.as_mut().ok_or_else(|| "indirect_site requires --index FILE at MCP startup".to_owned())
            .and_then(|active| active.with_bound_session(|session| {
                let report = why::indirect::report(session, target.as_deref(),
                    request.site.expect("validated site"), trace.map(|t| t.trace), verify)?;
                why::write(out, report, format, Some(session))
            })?)
    } else {
        bound.ok_or_else(|| "no guest image was bound at MCP startup".into())
            .and_then(|bound| match active.as_mut() {
                Some(active) => active.with_bound_session(|session| {
                    let report = why::bound(bound, Some(session), target.as_deref().map(Into::into), request, settings,
                        trace.map(|t| t.trace))?;
                    why::write(out, report, format, Some(session))
                })?,
                None => {
                    let report = why::bound(bound, None, target.as_deref().map(Into::into), request, settings,
                        trace.map(|t| t.trace))?;
                    why::write(out, report, format, None)
                }
            })
    };
    Ok(result)
}
