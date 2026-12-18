//! Inline machine learning and index-backed contract scaffolding.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::learn;
use super::{ToolContext, ToolResult, invalid, parse, with_active};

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


pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, out, .. } = context;
    let image = bound.map(|bound| bound.image);
    Ok(match name {
        "scaffold_machine" => {
            let request: learn::scaffold::Request = parse(arguments)?;
            let selected = request.validate().map_err(invalid)?;
            with_active(active, |active| selected.write(&mut active.session, out))
        }
        "learn_machine" => {
            let LearnMachine { contract, assume_default_mxcsr, include_initial_data, format } = parse(arguments)?;
            let contract = learn::Contract::inline(contract, image).map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| contract.write_bound(out, image, assume_default_mxcsr, include_initial_data, format))
        }
        _ => unreachable!("statically dispatched tool"),
    })
}
