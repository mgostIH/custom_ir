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

pub(super) fn proof_compare(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let request: BoundCompareRequest = parse(arguments)?;
    let bound = context.spec.target(context.bound).map_err(super::invalid)?;
    Ok(compare::run_bound(bound, request, &mut context.out).map(|_| ()))
}
