//! Unified `annotate` tool: overlay transactions can only publish to the startup path.
use std::{collections::BTreeMap, io::Write, path::PathBuf};

use ir_analysis::Pc;
use ir_index::{WorkspaceSession, overlay::{
    AnchoredLocal, LocalAnchor, Overlay, OverlayProvenance, ReturnLaneHint, SiteNote, Stamped, StructDef, StructField,
    anchors::stamp_opt, parse_address, parse_pc, pc_key, site_key,
}};
use ir_workbench::workspace::tx::{self, ConflictPolicy, EditOp, PlacementExpectation, Revision};
use serde::Deserialize;
use serde_json::Value;

use super::{InvalidParams, ToolContext, ToolResult, invalid, parse};
use crate::image_bytes::Image;

#[derive(Default)]
pub(super) struct State {
    pub value: Option<Overlay>,
    pub hypotheses: Vec<ir_index::overlay::HypothesisRecord>,
    pub(super) output: Option<PathBuf>,
    /// Immutable startup-bound identity/placement (never derived from mutable overlay metadata).
    pub(super) startup_sha1: Option<String>,
    pub(super) startup_base: Option<u64>,
}

enum Edit { Annotate, Define, Note, Batch, Undo, Status, AssumptionAdd, AssumptionList }

pub(super) fn annotate(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    if contains_null(&arguments) {
        return Err(invalid("overlay arguments do not accept null"));
    }
    let Some(obj) = arguments.as_object_mut() else {
        return Err(invalid("expected an object"));
    };
    let action = obj.remove("action")
        .and_then(|v| v.as_str().map(str::to_owned))
        .ok_or_else(|| invalid("annotate requires a string action"))?;
    let edit = match action.as_str() {
        "rename" => Edit::Annotate,
        "define_struct" => Edit::Define,
        "note" => Edit::Note,
        "batch" => Edit::Batch,
        "assumption_add" => Edit::AssumptionAdd,
        "assumption_list" => Edit::AssumptionList,
        "status" => Edit::Status,
        "undo" => Edit::Undo,
        other => return Err(invalid(format!(
            "unknown annotate action {other:?}; expected rename, define_struct, note, batch, assumption_add, assumption_list, status, or undo"
        ))),
    };
    write(edit, arguments, context)
}

fn write(edit: Edit, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    if matches!(edit, Edit::Batch) {
        const MAX_BATCH_OPS: usize = 4096;
        let BatchArgs { ops, policy, expected_revision, dry_run } = parse(arguments)?;
        if ops.is_empty() {
            return Err(invalid("annotate(batch) requires at least one op"));
        }
        if ops.len() > MAX_BATCH_OPS {
            return Err(invalid(format!("annotate(batch) exceeds {MAX_BATCH_OPS} ops")));
        }
        if ops.iter().any(|op| matches!(op, EditOp::SetImageBase { .. })) {
            return Err(invalid("annotate(batch) cannot change image_base; it must remain bound to the startup image"));
        }
        let path = context.overlay.output.as_deref().expect("writable overlay required by registry").to_path_buf();
        let current = context.overlay.value.as_ref().expect("writable overlay loaded at startup");
        let expected_sha1 = context.overlay.startup_sha1.clone().unwrap_or_else(|| current.image_sha1.clone());
        let expected_base = context.overlay.startup_base;
        let placement = PlacementExpectation::from_bound_base(expected_base);
        if expected_base.is_none() && current.image_base.is_some() {
            return Err(invalid("overlay image_base is set for an unmapped index placement"));
        }
        let rev = expected_revision.map(Revision).unwrap_or(Revision(current.revision));
        let policy = match policy.as_deref() {
            None | Some("fail") => ConflictPolicy::Fail,
            Some("skip") => ConflictPolicy::Skip,
            Some("merge") => ConflictPolicy::Merge,
            Some("replace") => ConflictPolicy::Replace,
            Some(other) => return Err(invalid(format!("invalid policy {other:?}; expected fail, skip, merge, or replace"))),
        };
        if dry_run.unwrap_or(false) {
            let preview = tx::preview_with_placement(&path, &expected_sha1, placement, Some(rev), policy, &ops)
                .map_err(invalid)?;
            let text = serde_json::to_string_pretty(&preview).map_err(|e| invalid(e.to_string()))?;
            return Ok(writeln!(context.out, "{text}").map_err(|e| e.to_string()));
        }
        let (res, ov, hyps) = tx::commit_returning_state_with_placement(&path, &expected_sha1, placement, Some(rev), policy, &ops)
            .map_err(invalid)?;
        let next_ov = ov.ok_or_else(|| invalid("batch committed but no overlay returned; check status before retrying"))?;
        context.overlay.value = Some(next_ov);
        context.overlay.hypotheses = hyps;
        let text = serde_json::to_string_pretty(&res).map_err(|e| invalid(e.to_string()))?;
        return Ok(writeln!(context.out, "{text}").map_err(|e| e.to_string()));
    }
    if matches!(edit, Edit::AssumptionList) {
        let EmptyArgs {} = parse(arguments)?;
        let path = context.overlay.output.as_deref().expect("writable overlay required by registry").to_path_buf();
        let records = tx::read_assumptions_consistent_shared(&path).map_err(invalid)?;
        let text = serde_json::to_string_pretty(&serde_json::json!({ "assumptions": records }))
            .map_err(|e| invalid(e.to_string()))?;
        return Ok(writeln!(context.out, "{text}").map_err(|e| e.to_string()));
    }
    if matches!(edit, Edit::AssumptionAdd) {
        let AssumptionAddArgs { id, statement, entry, rationale, provenance } = parse(arguments)?;
        let path = context.overlay.output.as_deref().expect("writable overlay required by registry").to_path_buf();
        let current = context.overlay.value.as_ref().expect("writable overlay loaded at startup");
        let expected_sha1 = context.overlay.startup_sha1.clone().unwrap_or_else(|| current.image_sha1.clone());
        let expected_base = context.overlay.startup_base;
        let placement = PlacementExpectation::from_bound_base(expected_base);
        if expected_base.is_none() && current.image_base.is_some() {
            return Err(invalid("overlay image_base is set for an unmapped index placement"));
        }
        let proposal = ir_index::overlay::AssumptionProposal {
            format_version: ir_index::overlay::ASSUMPTIONS_VERSION,
            id: id.clone(),
            entry,
            statement,
            rationale,
            provenance: provenance.unwrap_or(OverlayProvenance::Agent),
        };
        proposal.validate().map_err(invalid)?;
        let op = EditOp::UpsertAssumption { proposal };
        let (res, ov, hyps) = tx::commit_returning_state_with_placement(
            &path,
            &expected_sha1,
            placement,
            Some(Revision(current.revision)),
            ConflictPolicy::Replace,
            &[op],
        )
        .map_err(invalid)?;
        let next_ov = ov.ok_or_else(|| invalid("assumption committed but no overlay returned; check assumption_list before retrying"))?;
        context.overlay.value = Some(next_ov);
        context.overlay.hypotheses = hyps;
        let report = serde_json::json!({
            "id": id,
            "revision": res.revision.get(),
            "changed": res.changed,
        });
        let text = serde_json::to_string_pretty(&report).map_err(|e| invalid(e.to_string()))?;
        return Ok(writeln!(context.out, "{text}").map_err(|e| e.to_string()));
    }
    if matches!(edit, Edit::Status) {
        let EmptyArgs {} = parse(arguments)?;
        let path = context.overlay.output.as_deref().expect("writable overlay required by registry");
        let report = tx::status(path).map_err(invalid)?;
        let text = serde_json::to_string_pretty(&report).map_err(|e| invalid(e.to_string()))?;
        return Ok(writeln!(context.out, "{text}").map_err(|e| e.to_string()));
    }
    if matches!(edit, Edit::Undo) {
        let UndoArgs { expected_revision } = parse(arguments)?;
        let path = context.overlay.output.as_deref().expect("writable overlay required by registry").to_path_buf();
        let current = context.overlay.value.as_ref().expect("writable overlay loaded at startup");
        let retained_rev = Revision(current.revision);
        if let Some(want) = expected_revision
            && want != retained_rev.get()
        {
            return Err(invalid(format!(
                "stale presentation revision: expected {want}, session has {}; check status before undoing",
                retained_rev.get()
            )));
        }
        let expected_sha1 = context.overlay.startup_sha1.clone().unwrap_or_else(|| current.image_sha1.clone());
        let expected_base = context.overlay.startup_base;
        let placement = PlacementExpectation::from_bound_base(expected_base);
        if expected_base.is_none() && current.image_base.is_some() {
            return Err(invalid("overlay image_base is set for an unmapped index placement"));
        }
        let (next, ov, hyps) = tx::undo_returning_state_with_placement(&path, Some(retained_rev), Some(&expected_sha1), placement)
            .map_err(invalid)?;
        let next_ov = ov.ok_or_else(|| invalid("undo completed but no overlay returned; check status before retrying"))?;
        // Defense-in-depth; undo_returning_state_with_placement already enforced this before publication under lock.
        if expected_base.is_none() && next_ov.image_base.is_some() {
            return Err(invalid("overlay image_base is set for an unmapped index placement"));
        }
        context.overlay.value = Some(next_ov);
        context.overlay.hypotheses = hyps;
        return Ok(writeln!(context.out, "undone to revision {}", next.get()).map_err(|e| e.to_string()));
    }
    let image = context.bound.map(|bound| bound.image);
    match context.active.as_mut() {
        Some(active) => {
            let outcome = active.with_bound_session(|session| context.overlay.write(edit, arguments, Some(session), image));
            match outcome {
                Ok(result) => result?,
                Err(message) => return Ok(Err(message)),
            }
        }
        None => context.overlay.write(edit, arguments, None, image)?,
    }
    Ok(writeln!(context.out, "overlay updated").map_err(|e| e.to_string()))
}

impl State {
    pub fn writable(&self) -> bool { self.output.is_some() }

    fn write(&mut self, edit: Edit, arguments: Value, index: Option<&mut WorkspaceSession>, image: Option<&Image>) -> Result<(), InvalidParams> {
        let abi = image.map(|image| image.abi()).or_else(|| index.as_ref()?.header().guest_abi());
        let path = self.output.as_deref().expect("writable overlay required by registry").to_path_buf();
        let overlay = self.value.as_ref().expect("writable overlay loaded at startup");
        let expected_sha1 = self.startup_sha1.clone().unwrap_or_else(|| overlay.image_sha1.clone());
        let expected_base = self.startup_base;
        let placement = PlacementExpectation::from_bound_base(expected_base);
        if expected_base.is_none() && overlay.image_base.is_some() {
            return Err(invalid("overlay image_base is set for an unmapped index placement"));
        }
        let expected_rev = Revision(overlay.revision);
        let op = match edit {
            Edit::Annotate => {
                let Annotate { kind, target, name, comment, param_names, param_types, locals, return_hint, type_hint, provenance } = parse(arguments)?;
                let function_metadata = param_names.is_some() || param_types.is_some() || locals.is_some() || return_hint.is_some();
                if name.is_none() && comment.is_none() && type_hint.is_none() && !function_metadata {
                    return Err(invalid("annotate(rename) requires a name, comment, type or function metadata"));
                }
                if locals.as_ref().is_some_and(Vec::is_empty) || param_names.as_ref().is_some_and(BTreeMap::is_empty)
                    || param_types.as_ref().is_some_and(BTreeMap::is_empty) {
                    return Err(invalid("locals and parameter maps must be nonempty when supplied"));
                }
                let prov = provenance.unwrap_or(OverlayProvenance::Agent);
                match kind {
                    SymbolKind::Function => {
                        if type_hint.is_some() { return Err(invalid("type_hint is global-only; use return_hint for a function")); }
                        let entry = function(overlay, index, image, &target)?;
                        let existing = overlay.function(entry).map_or(&[][..], |note| note.locals.as_slice());
                        let locals = stamp_locals(locals.unwrap_or_default(), existing, prov)?;
                        EditOp::SetFunction {
                            key: pc_key(entry).to_string(),
                            name: stamp_opt(name, prov),
                            comment: stamp_opt(comment, prov),
                            return_hint: return_hint.map(|v| Stamped::new(v, prov)),
                            param_names: param_names.unwrap_or_default().into_iter().map(|(k, v)| (k, Stamped::new(v, prov))).collect(),
                            param_types: param_types.unwrap_or_default().into_iter().map(|(k, v)| (k, Stamped::new(v, prov))).collect(),
                            locals,
                        }
                    }
                    SymbolKind::Global => {
                        if function_metadata { return Err(invalid("parameters, locals and return_hint are function-only")); }
                        let addr = parse_address(&target).ok_or_else(|| invalid("expected a hexadecimal global address"))?;
                        let addr = match abi {
                            Some(abi) => ir_index::GuestDataAddr::resolve(abi, addr).map_err(invalid)?.get(),
                            None => addr,
                        };
                        EditOp::SetGlobal {
                            key: format!("{addr:#x}"),
                            name: stamp_opt(name, prov),
                            type_hint: stamp_opt(type_hint, prov),
                            comment: stamp_opt(comment, prov),
                        }
                    }
                }
            }
            Edit::Define => {
                let Define { name, size, fields, provenance } = parse(arguments)?;
                let prov = provenance.unwrap_or(OverlayProvenance::Agent);
                let fields = fields.into_iter().map(|mut f| { f.provenance = prov; f }).collect();
                EditOp::SetStruct { name, def: StructDef { size: size.map(|v| Stamped::new(v, prov)), fields } }
            }
            Edit::Note => {
                let Note { function: owner, pc, comment, decoded_string, evaluated_bytes_hex, provenance } = parse(arguments)?;
                if comment.is_none() && decoded_string.is_none() && evaluated_bytes_hex.is_none() {
                    return Err(invalid("annotate(note) needs a comment, decoded string, or evaluated bytes"));
                }
                let mut index = index;
                let entry = function(overlay, index.as_deref_mut(), image, &owner)?;
                let isa = index.map(|session| session.header().semantic_contract.isa.as_str());
                let mut selector = ir_index::overlay::PcSelector::parse(&pc)
                    .ok_or_else(|| invalid("annotate(note) expects pc as 0xPC or 0xPC/ctxN"))?;
                if selector.context.is_none() && !(abi.is_some_and(|a| a.name == arch_common::abi::AAPCS.name) && selector.pc & 1 != 0) {
                    selector.context = Some(entry.0);
                }
                let source = coordinate(image, isa, selector)?;
                let prov = provenance.unwrap_or(OverlayProvenance::Agent);
                let note = SiteNote {
                    comment: comment.map(|v| Stamped::new(v, prov)),
                    evaluated_provenance: (decoded_string.is_some() || evaluated_bytes_hex.is_some()).then_some(prov),
                    decoded_string,
                    decoded_utf16le: None,
                    evaluated_bytes_hex,
                };
                EditOp::SetSiteNote { key: site_key(entry, source).to_string(), note }
            }
            Edit::Batch | Edit::Status | Edit::Undo | Edit::AssumptionAdd | Edit::AssumptionList => unreachable!("handled in write()"),
        };
        let (_, ov, hyps) = tx::commit_returning_state_with_placement(&path, &expected_sha1, placement, Some(expected_rev), ConflictPolicy::Replace, &[op])
            .map_err(invalid)?;
        self.value = Some(ov.ok_or_else(|| invalid("edit committed but no overlay returned; check status before retrying"))?);
        self.hypotheses = hyps;
        Ok(())
    }
}

fn contains_null(value: &Value) -> bool {
    match value {
        Value::Null => true,
        Value::Array(values) => values.iter().any(contains_null),
        Value::Object(values) => values.values().any(contains_null),
        Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

fn function(overlay: &Overlay, index: Option<&mut WorkspaceSession>, image: Option<&Image>, target: &str) -> Result<Pc, InvalidParams> {
    let selected = |Pc(ctx, pc)| coordinate(image, None, ir_index::overlay::PcSelector { pc, context: Some(ctx) });
    if target.trim().is_empty() || target.len() > 1024 || !target.chars().all(crate::image_bytes::printable) {
        return Err(invalid("expected a printable nonempty function selector up to 1024 bytes"));
    }
    let mut isa = None;
    if let Some(index) = index {
        match index.select_entry(target, Some(overlay)) {
            Ok(entry) => return selected(entry),
            Err(error) if !error.starts_with("no indexed function or target matching") => return Err(invalid(error)),
            Err(_) => isa = Some(index.header().semantic_contract.isa.as_str()),
        }
    }
    let mut found = overlay.functions.iter().filter_map(|(key, note)| {
        (note.name_str() == Some(target)).then(|| parse_pc(key)).flatten()
    });
    if let Some(first) = found.next() {
        if found.next().is_some() { return Err(invalid("ambiguous overlay function; use 0xPC/ctxN")); }
        return selected(first);
    }
    let selector = ir_index::overlay::PcSelector::parse(target).ok_or_else(|| invalid("unknown function name or PC; use an indexed or overlay name, or 0xPC[/ctxN]"))?;
    coordinate(image, isa, selector)
}

fn coordinate(image: Option<&Image>, isa: Option<&str>, selector: ir_index::overlay::PcSelector) -> Result<Pc, InvalidParams> {
    if let Some(image) = image {
        return ir_index::GuestCodePc::resolve(image.abi(), selector).map(|pc| pc.address().into()).map_err(invalid);
    }
    let selector = if let Some(isa) = isa { selector.normalize(isa).map_err(invalid)? } else { selector };
    Ok(selector.resolve(0))
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum SymbolKind { Function, Global }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Annotate {
    kind: SymbolKind,
    #[serde(alias = "selector")]
    target: String,
    name: Option<String>,
    comment: Option<String>,
    param_names: Option<BTreeMap<String, String>>,
    param_types: Option<BTreeMap<String, String>>,
    return_hint: Option<ReturnLaneHint>,
    locals: Option<Vec<LocalInput>>,
    type_hint: Option<String>,
    provenance: Option<OverlayProvenance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LocalInput {
    body_id: Option<String>,
    anchor: LocalAnchor,
    name: String,
    type_hint: Option<String>,
    enum_ref: Option<String>,
    comment: Option<String>,
}

fn stamp_locals(mut inputs: Vec<LocalInput>, existing: &[AnchoredLocal], prov: OverlayProvenance)
    -> Result<Vec<AnchoredLocal>, InvalidParams>
{
    let mut seen = std::collections::BTreeSet::new();
    for input in &mut inputs {
        if let Some(body) = &mut input.body_id { body.make_ascii_lowercase(); }
        if !seen.insert((&input.anchor, &input.body_id)) {
            return Err(invalid("duplicate local anchor and body_id"));
        }
    }
    inputs.into_iter().map(|input| {
        let mut body_id = input.body_id;
        let mut matching = existing.iter().filter(|l| l.anchor == input.anchor
            && match (l.body_id.as_deref(), body_id.as_deref()) {
                (Some(old), Some(new)) => old.eq_ignore_ascii_case(new),
                (None, None) => true,
                (None, Some(_)) | (Some(_), None) => false,
            });
        if let Some(old) = matching.next() {
            if matching.next().is_some() { return Err(invalid("ambiguous existing local anchor and body_id")); }
            body_id.clone_from(&old.body_id);
        }
        Ok(AnchoredLocal {
            body_id, anchor: input.anchor, name: Stamped::new(input.name, prov),
            type_hint: stamp_opt(input.type_hint, prov), enum_ref: input.enum_ref, comment: stamp_opt(input.comment, prov),
        })
    }).collect()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Define {
    name: String,
    size: Option<u64>,
    fields: Vec<StructField>,
    provenance: Option<OverlayProvenance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EmptyArgs {}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UndoArgs {
    expected_revision: Option<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BatchArgs {
    ops: Vec<EditOp>,
    policy: Option<String>,
    expected_revision: Option<u64>,
    dry_run: Option<bool>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AssumptionAddArgs {
    id: String,
    statement: String,
    entry: Option<String>,
    rationale: Option<String>,
    provenance: Option<OverlayProvenance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Note {
    function: String,
    pc: String,
    comment: Option<String>,
    decoded_string: Option<String>,
    evaluated_bytes_hex: Option<String>,
    provenance: Option<OverlayProvenance>,
}
