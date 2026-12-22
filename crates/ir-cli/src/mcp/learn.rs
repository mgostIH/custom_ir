//! Inline machine learning and index-backed contract scaffolding.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::learn;
use super::{ToolContext, ToolResult, invalid, parse};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LearnMachine {
    contract: Value,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    include_initial_data: bool,
    #[serde(default)]
    format: Format,
}

pub(super) fn scaffold_machine(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, spec, .. } = context;
    let request: learn::scaffold::Request = parse(arguments)?;
    let selected = request.validate().map_err(invalid)?;
    Ok(spec.with_index(active, |active| active.with_bound_session(|session| selected.write(session, out))?))
}

pub(super) fn learn_machine(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { bound, out, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let LearnMachine { contract, assume_default_mxcsr, include_initial_data, format } = parse(arguments)?;
    let contract = learn::Contract::inline(contract, image).map_err(invalid)?;
    Ok(spec.target(image).map_err(str::to_owned)
        .and_then(|image| contract.write_bound(out, image, assume_default_mxcsr, include_initial_data, format)))
}
