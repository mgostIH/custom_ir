//! Thin MCP shims delegating directly to the shared typed `crate::proof` and
//! `crate::compare` cores so CLI and MCP have strict JSON parity.
use std::io::Write;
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

pub(super) fn export_lean(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        #[serde(default)]
        symbol: Option<String>,
        #[serde(default)]
        entry: Option<String>,
        #[serde(default)]
        name: Option<String>,
        #[serde(default)]
        right_symbol: Option<String>,
        #[serde(default)]
        right_entry: Option<String>,
        #[serde(default)]
        right_name: Option<String>,
        #[serde(default)]
        view: crate::export_lean::LeanView,
        #[serde(default)]
        mem2reg: bool,
        #[serde(default)]
        assume_default_mxcsr: bool,
        #[serde(default)]
        with_semantics: bool,
    }
    let rev_id = super::patch::peel_revision_id(&mut arguments)?;
    let r: Request = parse(arguments)?;
    let base_bound = context.spec.target(context.bound).map_err(super::invalid)?;
    let patched_bound;
    let bound = if let Some(raw_rev) = rev_id.as_deref()
        && let Some(stored) = match context.revisions.resolve(raw_rev) {
            Ok(s) => s,
            Err(msg) => return Ok(Err(msg)),
        }
    {
        context.index_metadata = false;
        let note = super::patch::index_unavailable_note(context.active.as_ref(), &stored.meta);
        context.patch_meta = Some(stored.meta.json(note.as_deref()));
        patched_bound = crate::check::BoundImage {
            image: &stored.image,
            cartridge: None,
            receipts: None,
            project_data: None,
        };
        &patched_bound
    } else {
        base_bound
    };
    let left = crate::export_lean::ExportLeanSide {
        symbol: r.symbol,
        entry: r.entry,
        name: r.name,
    };
    let right_side = (r.right_symbol.is_some() || r.right_entry.is_some() || r.right_name.is_some())
        .then_some(crate::export_lean::ExportLeanSide {
            symbol: r.right_symbol,
            entry: r.right_entry,
            name: r.right_name,
        });
    let opts = crate::export_lean::ExportOptions {
        view: r.view,
        mem2reg: r.mem2reg,
        assume_default_mxcsr: r.assume_default_mxcsr,
        with_semantics: r.with_semantics,
    };
    let right = right_side.as_ref().map(|s| (bound, s));
    Ok(crate::export_lean::render_bound(bound, &left, right, opts)
        .and_then(|source| context.out.write_all(source.as_bytes()).map_err(|e| e.to_string())))
}
