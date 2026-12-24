//! Startup image bytes and image-backed evaluation tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{eval, image_bytes};
use super::{ToolContext, ToolResult, invalid, parse};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadImageBytes {
    address: ImageAddress,
    length: usize,
    #[serde(default)]
    words: Option<image_bytes::WordFormat>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

pub(super) fn read_image_bytes(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let ToolContext { out, bound, spec, revisions, patch_meta, .. } = context;
    let image = bound.map(|bound| bound.image);
    let ReadImageBytes { address, length, words } = parse(arguments)?;
    let address = match address {
        ImageAddress::Number(address) => address,
        ImageAddress::Hex(text) => image_bytes::parse_address(&text).ok_or_else(|| invalid("invalid guest address"))?,
    };
    image_bytes::check_length(length).map_err(invalid)?;
    let base_image = match spec.target(image) { Ok(image) => image, Err(message) => return Ok(Err(message.into())) };
    let stored = match rev_id.as_deref().map(|id| revisions.resolve(id)).transpose() {
        Ok(s) => s.flatten(),
        Err(msg) => return Ok(Err(msg)),
    };
    let image = if let Some(s) = stored {
        *patch_meta = Some(s.meta.json(None));
        &s.image
    } else {
        base_image
    };
    let address = image.data_address(address).map_err(invalid)?;
    if let Some(format) = words {
        let preview = image.read_words(address, length, format).map_err(invalid)?;
        Ok(image_bytes::write_words_preview(out, &preview, true).map_err(|error| error.to_string()))
    } else {
        let preview = image.read(address, length).map_err(invalid)?;
        Ok(image_bytes::write_preview(out, &preview, true).map_err(|error| error.to_string()))
    }
}

pub(super) fn search_image(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        #[serde(default)]
        text: Option<String>,
        #[serde(default)]
        bytes: Option<String>,
        #[serde(default)]
        pointer: Option<ImageAddress>,
        #[serde(default)]
        encoding: Option<crate::search_image::EncodingChoice>,
        #[serde(default)]
        ignore_case: bool,
        #[serde(default)]
        scope: crate::search_image::ScopeChoice,
        #[serde(default)]
        referenced: bool,
        #[serde(default)]
        limit: Option<usize>,
        #[serde(default)]
        result_offset: Option<usize>,
        #[serde(default)]
        format: crate::format::TextFormat,
    }
    let ToolContext { active, out, bound, spec, .. } = context;
    let image = bound.map(|bound| bound.image);
    let r: Request = parse(arguments)?;
    let mode = match (r.text, r.bytes, r.pointer) {
        (Some(pattern), None, None) => crate::search_image::SearchMode::Text {
            pattern,
            encoding: r.encoding.unwrap_or_default(),
            ignore_case: r.ignore_case,
        },
        (None, Some(hex), None) => {
            if r.encoding.is_some() || r.ignore_case {
                return Err(invalid("encoding and ignore_case require text"));
            }
            crate::search_image::SearchMode::Bytes { hex }
        }
        (None, None, Some(addr)) => {
            if r.encoding.is_some() || r.ignore_case {
                return Err(invalid("encoding and ignore_case require text"));
            }
            if r.referenced {
                return Err(invalid("referenced is only supported with text or bytes"));
            }
            let parsed = match addr {
                ImageAddress::Number(n) => n,
                ImageAddress::Hex(s) => image_bytes::parse_address(&s)
                    .ok_or_else(|| invalid("invalid pointer address"))?,
            };
            crate::search_image::SearchMode::Pointer { address: parsed }
        }
        (None, None, None) => return Err(invalid("search_image requires one of text, bytes, or pointer")),
        _ => return Err(invalid("text, bytes, and pointer are mutually exclusive")),
    };
    let req = crate::search_image::SearchRequest {
        mode,
        scope: r.scope,
        referenced_only: r.referenced,
        limit: r.limit,
        result_offset: r.result_offset.unwrap_or(0),
    };
    let json = r.format == crate::format::TextFormat::Json;
    let image = match spec.target(image) {
        Ok(image) => image,
        Err(message) => return Ok(Err(message.into())),
    };
    let is_bound = active.as_ref().is_some_and(super::Active::is_bound);
    let result = if is_bound {
        match active.as_mut().expect("bound active index").with_bound_session(|session| {
            crate::search_image::search_bound(image, Some(session), req, json, out)
        }) {
            Ok(inner) => inner,
            Err(message) => Err(message),
        }
    } else if req.referenced_only {
        Err("referenced requires a matching index bound to the startup image".into())
    } else {
        crate::search_image::search_bound(image, None, req, json, out)
    };
    Ok(result)
}

pub(super) fn eval_function(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let ToolContext { active, out, bound, spec, revisions, index_metadata, patch_meta, .. } = context;
    let image = bound.map(|bound| bound.image);
    let request = parse::<eval::SingleOptions>(arguments)?.validate().map_err(invalid)?;
    Ok(spec.target(image).map_err(str::to_owned)
        .and_then(|image| {
            if let Some(raw_rev) = rev_id.as_deref()
                && let Some(stored) = revisions.resolve(raw_rev)?
            {
                let note = super::patch::index_unavailable_note(active.as_ref(), &stored.meta);
                *index_metadata = false;
                *patch_meta = Some(stored.meta.json(note.as_deref()));
                return request.evaluate(&stored.image, None);
            }
            match active.as_mut() {
                Some(active) => active.with_bound_session(|session| request.evaluate(image, Some(session)))?,
                None => request.evaluate(image, None),
            }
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
