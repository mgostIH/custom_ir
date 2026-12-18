//! Startup image bytes and image-backed evaluation tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{eval, image_bytes};
use super::{ToolContext, ToolResult, invalid, parse, with_active};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadImageBytes { address: ImageAddress, length: usize }

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, bound, trace, .. } = context;
    let image = bound.map(|bound| bound.image);
    Ok(match name {
        "read_image_bytes" => {
            let ReadImageBytes { address, length } = parse(arguments)?;
            let address = match address {
                ImageAddress::Number(address) => address,
                ImageAddress::Hex(text) => image_bytes::parse_address(&text).ok_or_else(|| invalid("invalid guest address"))?,
            };
            image_bytes::check_length(length).map_err(invalid)?;
            if let Some(image) = image {
                let address = image.data_address(address).map_err(invalid)?;
                let preview = image.read(address, length).map_err(invalid)?;
                image_bytes::write_preview(out, &preview, true).map_err(|error| error.to_string())
            } else {
                Err("no guest image was bound at MCP startup".into())
            }
        }
        "eval_function" => {
            let request: eval::SingleOptions = parse(arguments)?;
            request.validate().map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| eval::single(image, active.as_mut().map(|active| &mut active.session), &request))
                .and_then(|result| eval::write_json(out, &result))
        }
        "eval_snapshot" => {
            let request: eval::SnapshotOptions = parse(arguments)?;
            match (image, *trace) {
                (Some(image), Some(trace)) => request.evaluate(image, active.as_mut().map(|a| &mut a.session), trace.trace)
                    .and_then(|result| eval::write_json(out, &result)),
                _ => Err("no trace and guest image were bound at MCP startup".into()),
            }
        }
        "eval_call_sites" => {
            let request: eval::BatchOptions = parse(arguments)?;
            request.validate().map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| with_active(active, |active| {
                    let result = eval::batch(image, &mut active.session, &request)?;
                    eval::write_json(out, &result)
                }))
        }
        _ => unreachable!("statically dispatched tool"),
    })
}
