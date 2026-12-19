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
