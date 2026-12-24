//! Thin MCP shims delegating directly to the shared typed `crate::proof` and
//! `crate::compare` cores so CLI and MCP have strict JSON parity.
use serde_json::Value;

use crate::{
    compare::{self, BoundCompareRequest},
    proof::{self, LemmaRequest, ProposeRequest},
};

use super::{ToolContext, ToolResult, parse};

fn emit(result: Result<Value, String>, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    Ok(result.and_then(|value| {
        serde_json::to_writer(&mut context.out, &value)
            .and_then(|()| writeln_json(&mut context.out))
            .map_err(|e| e.to_string())
    }))
}

fn writeln_json(out: &mut impl std::io::Write) -> serde_json::Result<()> {
    out.write_all(b"\n").map_err(serde_json::Error::io)
}

pub(super) fn proof_lemma(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let request: LemmaRequest = parse(arguments)?;
    emit(proof::run_lemma(request), context)
}

pub(super) fn proof_propose(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let request: ProposeRequest = parse(arguments)?;
    emit(proof::run_propose(request), context)
}

pub(super) fn proof_compare(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let request: BoundCompareRequest = parse(arguments)?;
    let bound = context.spec.target(context.bound).map_err(super::invalid)?;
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
