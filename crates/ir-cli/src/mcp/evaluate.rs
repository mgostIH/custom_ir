//! Startup image reads, search, disassembly, and image-backed evaluation tools.
use serde::Deserialize;
use serde_json::Value;
use crate::{eval, format::TextFormat as Format, image_bytes};
use super::{InvalidParams, ToolContext, ToolResult, invalid, parse};

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum ReadMode { Bytes, Search }

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

fn resolve_addr_alias(
    address: Option<ImageAddress>,
    addr: Option<ImageAddress>,
) -> Result<u64, InvalidParams> {
    let parse_one = |a: ImageAddress| match a {
        ImageAddress::Number(n) => Ok(n),
        ImageAddress::Hex(s) => image_bytes::parse_address(&s).ok_or_else(|| {
            invalid("invalid guest address; use a nonnegative integer or a hex string such as '0x1000'")
        }),
    };
    match (address, addr) {
        (Some(a), None) => parse_one(a),
        (None, Some(b)) => parse_one(b),
        (Some(a), Some(b)) => {
            let pa = parse_one(a)?;
            let pb = parse_one(b)?;
            if pa != pb {
                return Err(invalid("conflicting 'address' and 'addr' arguments"));
            }
            Ok(pa)
        }
        (None, None) => Err(invalid("requires 'address' (or alias 'addr')")),
    }
}

pub(super) fn read_image(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        #[serde(default)]
        mode: Option<ReadMode>,
        #[serde(default)]
        address: Option<ImageAddress>,
        #[serde(default)]
        addr: Option<ImageAddress>,
        #[serde(default)]
        length: Option<usize>,
        #[serde(default)]
        words: Option<image_bytes::WordFormat>,
        #[serde(default)]
        text: Option<String>,
        #[serde(default)]
        bytes: Option<String>,
        #[serde(default)]
        pointer: Option<ImageAddress>,
        #[serde(default)]
        encoding: Option<crate::search_image::EncodingChoice>,
        #[serde(default)]
        ignore_case: Option<bool>,
        #[serde(default)]
        scope: Option<crate::search_image::ScopeChoice>,
        #[serde(default)]
        referenced: Option<bool>,
        #[serde(default)]
        limit: Option<usize>,
        #[serde(default)]
        result_offset: Option<usize>,
        #[serde(default)]
        format: Option<Format>,
    }
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    if arguments.as_object().is_some_and(|o| o.values().any(Value::is_null)) {
        return Err(invalid("read_image arguments do not accept null"));
    }
    let r: Request = parse(arguments)?;
    let has_bytes_fields = r.address.is_some() || r.addr.is_some() || r.length.is_some() || r.words.is_some();
    let has_search_fields = r.text.is_some() || r.bytes.is_some() || r.pointer.is_some()
        || r.encoding.is_some() || r.ignore_case.is_some() || r.scope.is_some()
        || r.referenced.is_some() || r.limit.is_some() || r.result_offset.is_some();
    let mode = match r.mode {
        Some(ReadMode::Bytes) => {
            if has_search_fields {
                return Err(invalid("conflicting search fields with mode='bytes'"));
            }
            if r.format == Some(Format::Text) {
                return Err(invalid("bytes reads emit JSON only"));
            }
            ReadMode::Bytes
        }
        Some(ReadMode::Search) => {
            if has_bytes_fields {
                return Err(invalid("conflicting bytes fields with mode='search'"));
            }
            ReadMode::Search
        }
        None => match (has_bytes_fields, has_search_fields) {
            (true, false) => {
                if r.format == Some(Format::Text) {
                    return Err(invalid("bytes reads emit JSON only"));
                }
                ReadMode::Bytes
            }
            (false, true) => ReadMode::Search,
            (true, true) => {
                return Err(invalid("conflicting bytes and search fields; specify mode or use one mode's fields"));
            }
            (false, false) => {
                return Err(invalid("read_image requires bytes fields (address/addr and length) or search fields (text, bytes, or pointer)"));
            }
        },
    };
    match mode {
        ReadMode::Bytes => {
            let length = r.length.ok_or_else(|| invalid("missing required field 'length' for bytes read"))?;
            let address = resolve_addr_alias(r.address, r.addr)?;
            image_bytes::check_length(length).map_err(invalid)?;
            let ToolContext { out, bound, spec, revisions, patch_meta, .. } = context;
            let base_image = match spec.target(bound.map(|b| b.image)) {
                Ok(image) => image,
                Err(message) => return Ok(Err(message.into())),
            };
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
            if let Some(format) = r.words {
                let preview = image.read_words(address, length, format).map_err(invalid)?;
                Ok(image_bytes::write_words_preview(out, &preview, ir_sdk::ReportFormat::Json).map_err(|error| error.to_string()))
            } else {
                let preview = image.read(address, length).map_err(invalid)?;
                Ok(image_bytes::write_preview(out, &preview, ir_sdk::ReportFormat::Json).map_err(|error| error.to_string()))
            }
        }
        ReadMode::Search => {
            let ignore_case = r.ignore_case.unwrap_or(false);
            let referenced = r.referenced.unwrap_or(false);
            let search_mode = match (r.text, r.bytes, r.pointer) {
                (Some(pattern), None, None) => crate::search_image::SearchMode::Text {
                    pattern,
                    encoding: r.encoding.unwrap_or_default(),
                    ignore_case,
                },
                (None, Some(hex), None) => {
                    if r.encoding.is_some() || ignore_case {
                        return Err(invalid("encoding and ignore_case require text"));
                    }
                    crate::search_image::SearchMode::Bytes { hex }
                }
                (None, None, Some(addr)) => {
                    if r.encoding.is_some() || ignore_case {
                        return Err(invalid("encoding and ignore_case require text"));
                    }
                    if referenced {
                        return Err(invalid("referenced is only supported with text or bytes"));
                    }
                    let parsed = match addr {
                        ImageAddress::Number(n) => n,
                        ImageAddress::Hex(s) => image_bytes::parse_address(&s).ok_or_else(|| {
                            invalid("invalid pointer address; use a nonnegative integer or a hex string such as '0x1000'")
                        })?,
                    };
                    crate::search_image::SearchMode::Pointer { address: parsed }
                }
                (None, None, None) => return Err(invalid("search requires one of text, bytes, or pointer")),
                _ => return Err(invalid("text, bytes, and pointer are mutually exclusive")),
            };
            let req = crate::search_image::SearchRequest {
                mode: search_mode,
                scope: r.scope.unwrap_or_default(),
                referenced_only: referenced,
                limit: r.limit,
                result_offset: r.result_offset.unwrap_or(0),
            };
            let json = r.format.unwrap_or_default() == Format::Json;
            let ToolContext { active, out, bound, spec, revisions, index_metadata, patch_meta, .. } = context;
            let base = match spec.target(bound.map(|b| b.image)) {
                Ok(image) => image,
                Err(message) => return Ok(Err(message.into())),
            };
            if let Some(raw_rev) = rev_id.as_deref()
                && let Some(stored) = match revisions.resolve(raw_rev) {
                    Ok(s) => s,
                    Err(msg) => return Ok(Err(msg)),
                }
            {
                if req.referenced_only {
                    let note = super::patch::index_unavailable_note(active.as_ref(), &stored.meta)
                        .unwrap_or_else(|| stored.meta.unavailable_note("base"));
                    return Ok(Err(note));
                }
                *index_metadata = false;
                let note = super::patch::index_unavailable_note(active.as_ref(), &stored.meta);
                *patch_meta = Some(stored.meta.json(note.as_deref()));
                return Ok(crate::search_image::search_bound(&stored.image, None, req, json, out));
            }
            let is_bound = active.as_ref().is_some_and(super::Active::is_bound);
            let result = if is_bound {
                match active.as_mut().expect("bound active index").with_bound_session(|session| {
                    crate::search_image::search_bound(base, Some(session), req, json, out)
                }) {
                    Ok(inner) => inner,
                    Err(message) => Err(message),
                }
            } else if req.referenced_only {
                Err("referenced requires a matching index bound to the startup image".into())
            } else {
                crate::search_image::search_bound(base, None, req, json, out)
            };
            Ok(result)
        }
    }
}

pub(super) fn disasm_around_pc(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        #[serde(default)]
        address: Option<ImageAddress>,
        #[serde(default)]
        addr: Option<ImageAddress>,
        #[serde(default)]
        symbol: Option<String>,
        #[serde(default)]
        context: Option<u32>,
        #[serde(default)]
        before: Option<usize>,
        #[serde(default)]
        after: Option<usize>,
        #[serde(default)]
        max_bytes: Option<usize>,
        #[serde(default)]
        include_l0: bool,
        #[serde(default)]
        format: Format,
    }
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let ToolContext { active, out, bound, spec, revisions, index_metadata, patch_meta, .. } = context;
    let r: Request = parse(arguments)?;
    if r.symbol.is_some() && (r.address.is_some() || r.addr.is_some()) {
        return Err(invalid("symbol is mutually exclusive with address/addr"));
    }
    let parsed_addr = if r.symbol.is_none() {
        Some(match (r.address, r.addr) {
            (Some(ImageAddress::Hex(ref s)), None) | (None, Some(ImageAddress::Hex(ref s))) => {
                let sel = ir_index::overlay::PcSelector::parse(s)
                    .ok_or_else(|| invalid(format!("invalid address selector {s:?}; expected 0xPC[/ctxN]")))?;
                (sel.pc, sel.context)
            }
            (Some(ImageAddress::Hex(ref s)), Some(ImageAddress::Hex(ref t))) => {
                let sa = ir_index::overlay::PcSelector::parse(s)
                    .ok_or_else(|| invalid(format!("invalid address selector {s:?}; expected 0xPC[/ctxN]")))?;
                let sb = ir_index::overlay::PcSelector::parse(t)
                    .ok_or_else(|| invalid(format!("invalid address selector {t:?}; expected 0xPC[/ctxN]")))?;
                if sa != sb {
                    return Err(invalid("conflicting 'address' and 'addr' arguments"));
                }
                (sa.pc, sa.context)
            }
            (a, b) => (resolve_addr_alias(a, b)?, None),
        })
    } else {
        None
    };
    if let Some((_, Some(c1))) = parsed_addr
        && let Some(c2) = r.context
        && c1 != c2
    {
        return Err(invalid("conflicting context in address/symbol selector and context field"));
    }
    let base_image = match spec.target(bound.map(|b| b.image)) {
        Ok(img) => img,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let image = if let Some(raw_rev) = rev_id.as_deref()
        && let Some(stored) = match revisions.resolve(raw_rev) {
            Ok(s) => s,
            Err(msg) => return Ok(Err(msg)),
        }
    {
        *index_metadata = false;
        let note = super::patch::index_unavailable_note(active.as_ref(), &stored.meta);
        *patch_meta = Some(stored.meta.json(note.as_deref()));
        &stored.image
    } else {
        base_image
    };
    let (pc, parsed_ctx) = if let Some(sym) = r.symbol.as_deref() {
        let sel = match crate::disasm::resolve_disasm_symbol(image, sym) {
            Ok(s) => s,
            Err(msg) => return Ok(Err(msg)),
        };
        (sel.pc, sel.context)
    } else {
        parsed_addr.expect("validated non-symbol address selector")
    };
    if let (Some(c1), Some(c2)) = (parsed_ctx, r.context)
        && c1 != c2
    {
        return Err(invalid("conflicting context in address/symbol selector and context field"));
    }
    let req = crate::disasm::DisasmRequest {
        selector: ir_index::overlay::PcSelector {
            pc,
            context: r.context.or(parsed_ctx),
        },
        before: r.before.unwrap_or(crate::disasm::DEFAULT_BEFORE),
        after: r.after.unwrap_or(crate::disasm::DEFAULT_AFTER),
        max_bytes: r.max_bytes.unwrap_or(crate::disasm::DEFAULT_MAX_BYTES),
        include_l0: r.include_l0,
    };
    Ok(crate::disasm::disasm_around(image, &req)
        .and_then(|report| crate::disasm::write_report(out, &report, r.format == Format::Json)))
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
            let is_bound = active.as_ref().is_some_and(super::Active::is_bound);
            if is_bound {
                active
                    .as_mut()
                    .expect("bound active index")
                    .with_bound_session(|session| request.evaluate(image, Some(session)))?
            } else {
                if active.is_some() {
                    *index_metadata = false;
                }
                request.evaluate(image, None)
            }
        })
        .and_then(|result| eval::write_json(out, &result)))
}
