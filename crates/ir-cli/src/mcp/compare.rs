//! Unified `compare` MCP handler: inline L1 IR comparison or bound/patch image comparison.
use serde_json::Value;

use crate::compare::{self, BoundCompareRequest, Inline};

use super::{ToolContext, ToolResult, invalid, parse};

pub(super) fn compare(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let args = arguments.as_object_mut().ok_or_else(|| invalid("expected an object"))?;
    let has_inline = args.contains_key("left_ir") || args.contains_key("right_ir");
    let has_bound = args.contains_key("left") || args.contains_key("right") || args.contains_key("revision_id");
    if has_inline && has_bound {
        return Err(invalid("cannot mix inline left_ir/right_ir with bound left/right/revision_id"));
    }
    if has_inline {
        let request: Inline = parse(arguments)?;
        request.write(&mut context.out).map_err(invalid)?;
        return Ok(Ok(()));
    }
    if !has_bound {
        return Err(invalid("compare requires left_ir+right_ir or left+right"));
    }
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let explicit_text = arguments
        .get("options")
        .and_then(|o| o.get("format"))
        .and_then(Value::as_str)
        == Some("text");
    let request: BoundCompareRequest = parse(arguments)?;
    if explicit_text {
        return Err(invalid("bound compare emits JSON only"));
    }
    let Some(bound) = context.bound else {
        return Ok(Err("no guest image was bound at MCP startup".into()));
    };
    if let Some(raw_rev) = rev_id.as_deref()
        && let Some(stored) = match context.revisions.resolve(raw_rev) {
            Ok(s) => s,
            Err(msg) => return Ok(Err(msg)),
        }
    {
        context.index_metadata = false;
        let note = super::patch::index_unavailable_note(context.active.as_ref(), &stored.meta);
        context.patch_meta = Some(stored.meta.json(note.as_deref()));
        return Ok(compare::run_base_vs_patch(
            bound,
            &stored.image,
            request.left,
            request.right,
            request.options,
            &mut context.out,
        )
        .map(|_| ()));
    }
    Ok(compare::run_bound(bound, request, &mut context.out).map(|_| ()))
}
