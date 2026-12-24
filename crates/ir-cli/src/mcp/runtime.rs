use serde_json::Value;

use crate::{format::Format, runtime::{self, DiffArgs, DivergeArgs, LiveImage, PlanArgs, ProbeArgs}};
use super::{InvalidParams, ToolContext, ToolResult, invalid, parse};

fn reject_null(arguments: &Value) -> Result<(), InvalidParams> {
    if arguments.as_object().is_some_and(|obj| obj.values().any(Value::is_null)) {
        return Err(invalid("runtime arguments cannot be null"));
    }
    Ok(())
}

fn live<'a>(arguments: &Value, context: &ToolContext<'a, '_, '_>) -> Result<LiveImage<'a>, InvalidParams> {
    reject_null(arguments)?;
    context.spec.live(context.live)
}

pub(super) fn runtime_plan_probes(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    reject_null(&arguments)?;
    let args: PlanArgs = parse(arguments)?;
    let active = context.spec.index(context.active).map_err(|_| invalid("runtime_plan_probes requires --index at startup"))?;
    Ok(active.with_bound_session(|session| runtime::write_plan(session, args, Format::Json, &mut context.out))
        .and_then(|r| r))
}

pub(super) fn runtime_probe(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let (options, args) = parse::<ProbeArgs>(arguments)?.split();
    let result = match context.active.as_mut() {
        Some(active) => active.with_runtime_session(|session| runtime::probe(image, Some(session), options, &args, None))
            .and_then(|r| r),
        None => runtime::probe(image, None, options, &args, None),
    };
    Ok(result.and_then(|r| runtime::write_probe(&r, image.elf, Format::Json, &mut context.out)))
}

pub(super) fn runtime_diff_exec(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    Ok(runtime::diff(image, parse::<DiffArgs>(arguments)?, None)
        .and_then(|r| runtime::write_diff(&r, image.elf, Format::Json, &mut context.out)))
}

pub(super) fn runtime_diverge(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let (options, a, b) = parse::<DivergeArgs>(arguments)?.split();
    let result = match context.active.as_mut() {
        Some(active) => active.with_runtime_session(|session| runtime::diverge(image, Some(session), options, &a, &b, None))
            .and_then(|r| r),
        None => runtime::diverge(image, None, options, &a, &b, None),
    };
    Ok(result.and_then(|r| runtime::write_divergence(&r, image.elf, Format::Json, &mut context.out)))
}

fn trim_value_to_cap(mut value: Value, cap: usize) -> Result<Value, String> {
    // Reserve 1 byte for the trailing newline appended by emit_json.
    let fits = |v: &Value| serde_json::to_vec(v).is_ok_and(|bytes| bytes.len() < cap);
    if fits(&value) {
        return Ok(value);
    }
    let mut trimmed = false;
    for key in [
        "events", "diffs", "revision_history", "named_registers", "registers",
        "memory", "objects", "gba_scope", "attestation", "address_space",
        "stop_detail", "threads", "base_sha1", "effective_sha1", "revision_id",
        "previous_revision_id", "requested_revision_id", "cleanup_error",
    ] {
        if fits(&value) {
            break;
        }
        if let Some(obj) = value.as_object_mut()
            && obj.remove(key).is_some()
        {
            trimmed = true;
        }
    }
    if trimmed && let Some(obj) = value.as_object_mut() {
        obj.insert("truncated".into(), Value::Bool(true));
    }
    if fits(&value) {
        return Ok(value);
    }
    let sid = value.get("session_id").cloned();
    let act = value.get("action").or_else(|| value.get("state")).cloned();
    let mut minimal = serde_json::Map::new();
    if let Some(id) = sid {
        minimal.insert("session_id".into(), id);
    }
    if let Some(a) = act {
        minimal.insert("action".into(), a);
    }
    minimal.insert("truncated".into(), Value::Bool(true));
    let min_val = Value::Object(minimal);
    if fits(&min_val) {
        return Ok(min_val);
    }
    let sentinel = serde_json::json!({"truncated": true});
    if fits(&sentinel) {
        return Ok(sentinel);
    }
    Err("runtime output exceeds --max-output-bytes".into())
}

fn emit_json(result: Result<Value, String>, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let cap = context.cap;
    Ok(result.and_then(|value| {
        let fitted = trim_value_to_cap(value, cap)?;
        if fitted.get("truncated").and_then(Value::as_bool) == Some(true) {
            context.content_truncated = true;
        }
        serde_json::to_writer(&mut context.out, &fitted)
            .and_then(|()| std::io::Write::write_all(&mut context.out, b"\n").map_err(serde_json::Error::io))
            .map_err(|e| e.to_string())
    }))
}

fn live_session(arguments: &Value, context: &ToolContext<'_, '_, '_>) -> Result<(), InvalidParams> {
    reject_null(arguments)?;
    context.spec.live_session(context.live, context.gba_rom, context.gdb_extra)
}

pub(super) fn runtime_session_start(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    live_session(&arguments, context)?;
    if context.cap < 256 {
        return Err(invalid("runtime_session_start requires --max-output-bytes >= 256 so session_id cannot be truncated"));
    }
    let req: runtime::session::StartRequest = parse(arguments)?;
    let res = (|| {
        let resolved = match req.revision_id.as_deref() {
            None | Some("base") => None,
            Some(id) => {
                let Some(stored) = context.revisions.resolve(id)? else {
                    return Err(format!("unknown revision_id {id}"));
                };
                Some((
                    stored.meta.revision_id,
                    stored.meta.patches.clone(),
                    stored.meta.base_sha1.clone(),
                    stored.meta.static_base,
                ))
            }
        };
        if resolved.is_some() {
            context.index_metadata = false;
        }
        let mut value = context.sessions.start(context.live, context.gba_rom, context.gdb_extra, req, resolved)?;
        let sid = value.get("session_id").and_then(Value::as_u64);
        if sid.is_some_and(|id| context.sessions.is_patched_or_diverged(id)) {
            context.index_metadata = false;
        }
        let backend = value.get("backend").cloned();
        let mut trimmed = false;
        let fits_with = |v: &Value, reserve: usize| {
            serde_json::to_vec(v).is_ok_and(|bytes| bytes.len() + reserve < context.cap)
        };
        for key in ["gba_scope", "attestation", "address_space", "evidence_level", "code_generation", "objects", "base_sha1", "effective_sha1"] {
            // Reserve space for `,"truncated":true` (18 bytes) once any key is dropped
            // so the inner `truncated` flag never gets stripped back out.
            let reserve = if trimmed { 18 } else { 0 };
            if fits_with(&value, reserve) {
                break;
            }
            if let Some(obj) = value.as_object_mut()
                && obj.remove(key).is_some()
            {
                trimmed = true;
            }
        }
        if trimmed && let Some(obj) = value.as_object_mut() {
            obj.insert("truncated".into(), Value::Bool(true));
        }
        if !fits_with(&value, 0) {
            if let Some(id) = sid {
                let minimal = serde_json::json!({
                    "session_id": id,
                    "backend": backend,
                    "state": "live",
                    "truncated": true,
                });
                if fits_with(&minimal, 0) {
                    return Ok(minimal);
                }
                let _ = context.sessions.close(id);
            }
            return Err("runtime_session_start response exceeds --max-output-bytes; session closed".into());
        }
        Ok(value)
    })();
    emit_json(res, context)
}

pub(super) fn runtime_session_inspect(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    live_session(&arguments, context)?;
    let req: runtime::session::InspectRequest = parse(arguments)?;
    if context.sessions.is_patched_or_diverged(req.session_id) {
        context.index_metadata = false;
    }
    let res = context.sessions.inspect(req);
    emit_json(res, context)
}

pub(super) fn runtime_session_control(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    live_session(&arguments, context)?;
    let sid = arguments.get("session_id").and_then(Value::as_u64);
    if sid.is_some_and(|id| context.sessions.is_patched_or_diverged(id))
        || arguments.get("action").and_then(Value::as_str) == Some("apply_revision")
    {
        context.index_metadata = false;
    }
    let revisions = &*context.revisions;
    let res = context.sessions.control_json(arguments, &|id| {
        if id == "base" {
            return Ok((ir_image::RevisionId::BASE, ir_image::PatchSet::empty(), String::new(), 0));
        }
        let Some(stored) = revisions.resolve(id)? else {
            return Err(format!("unknown revision_id {id}"));
        };
        Ok((
            stored.meta.revision_id,
            stored.meta.patches.clone(),
            stored.meta.base_sha1.clone(),
            stored.meta.static_base,
        ))
    });
    if sid.is_some_and(|id| context.sessions.is_patched_or_diverged(id))
        || res.as_ref().is_ok_and(|v| v.get("patched") == Some(&Value::Bool(true)) || v.get("action").and_then(Value::as_str) == Some("apply_revision"))
    {
        context.index_metadata = false;
    }
    emit_json(res, context)
}

pub(super) fn runtime_session_close(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    live_session(&arguments, context)?;
    let req: runtime::session::CloseRequest = parse(arguments)?;
    if context.sessions.is_patched_or_diverged(req.session_id) {
        context.index_metadata = false;
    }
    let res = context.sessions.close(req.session_id);
    emit_json(res, context)
}

pub(super) fn runtime_session_extract_observations(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    live_session(&arguments, context)?;
    let req: runtime::session::ExtractRequest = parse(arguments)?;
    if context.sessions.is_patched_or_diverged(req.session_id) {
        context.index_metadata = false;
    }
    let res = context.sessions.extract_observations(req);
    emit_json(res, context)
}
