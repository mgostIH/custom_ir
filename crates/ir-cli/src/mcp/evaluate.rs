//! Startup image bytes and image-backed evaluation tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{eval, image_bytes};
use super::{ToolContext, ToolResult, invalid, parse};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadImageBytes { address: ImageAddress, length: usize }

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

pub(super) fn read_image_bytes(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { out, bound, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let ReadImageBytes { address, length } = parse(arguments)?;
    let address = match address {
        ImageAddress::Number(address) => address,
        ImageAddress::Hex(text) => image_bytes::parse_address(&text).ok_or_else(|| invalid("invalid guest address"))?,
    };
    image_bytes::check_length(length).map_err(invalid)?;
    let image = match spec.target(image) { Ok(image) => image, Err(message) => return Ok(Err(message.into())) };
    let address = image.data_address(address).map_err(invalid)?;
    let preview = image.read(address, length).map_err(invalid)?;
    Ok(image_bytes::write_preview(out, &preview, true).map_err(|error| error.to_string()))
}

pub(super) fn eval_function(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let request = parse::<eval::SingleOptions>(arguments)?.validate().map_err(invalid)?;
    Ok(spec.target(image).map_err(str::to_owned)
        .and_then(|image| match active.as_mut() {
            Some(active) => active.with_bound_session(|session| request.evaluate(image, Some(session)))?,
            None => request.evaluate(image, None),
        })
        .and_then(|result| eval::write_json(out, &result)))
}

pub(super) fn eval_snapshot(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, trace, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let request = parse::<eval::SnapshotOptions>(arguments)?.validate().map_err(invalid)?;
    Ok(match (spec.target(image), *trace) {
        (Ok(image), Some(trace)) => match active.as_mut() {
            Some(active) => active.with_bound_session(|session| request.evaluate(image, Some(session), trace.trace)).and_then(|r| r),
            None => request.evaluate(image, None, trace.trace),
        }
            .and_then(|result| eval::write_json(out, &result)),
        _ => Err("no trace and guest image were bound at MCP startup".into()),
    })
}

pub(super) fn eval_call_sites(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let request = parse::<eval::BatchOptions>(arguments)?.validate().map_err(invalid)?;
    Ok(spec.target(image).map_err(str::to_owned)
        .and_then(|image| spec.with_index(active, |active| {
            let result = active.with_bound_session(|session| request.evaluate(image, session))??;
            eval::write_json(out, &result)
        })))
}
