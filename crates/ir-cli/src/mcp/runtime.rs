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
    let session = &mut context.spec.index(context.active).map_err(|_| invalid("runtime_plan_probes requires --index at startup"))?.session;
    Ok(runtime::write_plan(session, args, Format::Json, &mut context.out))
}

pub(super) fn runtime_probe(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let index = context.active.as_mut().map(|active| &mut active.session);
    let (options, args) = parse::<ProbeArgs>(arguments)?.split();
    Ok(runtime::probe(image, index, options, &args, None)
        .and_then(|r| runtime::write_probe(&r, image.elf, Format::Json, &mut context.out)))
}

pub(super) fn runtime_diff_exec(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    Ok(runtime::diff(image, parse::<DiffArgs>(arguments)?, None)
        .and_then(|r| runtime::write_diff(&r, image.elf, Format::Json, &mut context.out)))
}

pub(super) fn runtime_diverge(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let index = context.active.as_mut().map(|active| &mut active.session);
    let (options, a, b) = parse::<DivergeArgs>(arguments)?.split();
    Ok(runtime::diverge(image, index, options, &a, &b, None)
        .and_then(|r| runtime::write_divergence(&r, image.elf, Format::Json, &mut context.out)))
}

fn emit_json(result: Result<Value, String>, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    Ok(result.and_then(|value| {
        serde_json::to_writer(&mut context.out, &value)
            .and_then(|()| std::io::Write::write_all(&mut context.out, b"\n").map_err(serde_json::Error::io))
            .map_err(|e| e.to_string())
    }))
}

pub(super) fn runtime_session_start(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let linux = live(&arguments, context)?;
    if context.cap < 256 {
        return Err(invalid("runtime_session_start requires --max-output-bytes >= 256 so session_id cannot be truncated"));
    }
    let req: runtime::session::StartRequest = parse(arguments)?;
    let res = context.sessions.start(Some(linux), None, req);
    emit_json(res, context)
}

pub(super) fn runtime_session_inspect(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _ = live(&arguments, context)?;
    let req: runtime::session::InspectRequest = parse(arguments)?;
    let res = context.sessions.inspect(req);
    emit_json(res, context)
}

pub(super) fn runtime_session_control(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _ = live(&arguments, context)?;
    let res = context.sessions.control_json(arguments);
    emit_json(res, context)
}

pub(super) fn runtime_session_diff_exec(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let mut obj = match arguments {
        Value::Object(map) => map,
        _ => return Err(invalid("expected an object")),
    };
    let Some(session_id) = obj.remove("session_id").and_then(|v| v.as_u64()) else {
        return Err(invalid("runtime_session_diff_exec requires session_id"));
    };
    if let Err(err) = context.sessions.ensure_live(session_id) {
        return Ok(Err(err));
    }
    let args: DiffArgs = parse(Value::Object(obj))?;
    Ok(runtime::diff(image, args, None).and_then(|r| {
        runtime::write_diff(&r, image.elf, Format::Json, &mut context.out)
    }))
}

pub(super) fn runtime_session_diverge(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let image = live(&arguments, context)?;
    let mut obj = match arguments {
        Value::Object(map) => map,
        _ => return Err(invalid("expected an object")),
    };
    let Some(session_id) = obj.remove("session_id").and_then(|v| v.as_u64()) else {
        return Err(invalid("runtime_session_diverge requires session_id"));
    };
    if let Err(err) = context.sessions.ensure_live(session_id) {
        return Ok(Err(err));
    }
    let index = context.active.as_mut().map(|active| &mut active.session);
    let (options, a, b) = parse::<DivergeArgs>(Value::Object(obj))?.split();
    Ok(runtime::diverge(image, index, options, &a, &b, None).and_then(|r| {
        runtime::write_divergence(&r, image.elf, Format::Json, &mut context.out)
    }))
}

pub(super) fn runtime_session_close(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _ = live(&arguments, context)?;
    let req: runtime::session::CloseRequest = parse(arguments)?;
    let res = context.sessions.close(req.session_id);
    emit_json(res, context)
}

pub(super) fn runtime_session_extract_observations(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _ = live(&arguments, context)?;
    let req: runtime::session::ExtractRequest = parse(arguments)?;
    let res = context.sessions.extract_observations(req.session_id, req.label);
    emit_json(res, context)
}
