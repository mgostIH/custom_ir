//! Bounded, startup-capability-gated in-memory `ImageRevision` store for MCP.
//!
//! Zero request-supplied filesystem paths are accepted. Revisions live in memory
//! (max 16 revisions, max 64 KiB total patch bytes each) and persist to
//! `<workspace>/patches/<name>.json` ONLY when `--writable-patches` (or
//! `--project` + `--writable-overlay`) was explicitly enabled at startup.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    path::PathBuf,
};

use ir_image::{ImageRevision, PatchEdit, PatchSet, RevisionId};
use ir_workbench::workspace::patches::{
    PATCH_SET_VERSION, PatchEditFile, PatchSetFile, decode_hex_bytes, diff_patch_sets,
    parse_hex_u64, save_workspace_patch, validate_patch_name,
};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{image_bytes::Image, patch::PatchMeta};

use super::{Active, InvalidParams, ToolContext, ToolResult, invalid, parse};

pub(super) const MAX_REVISIONS: usize = 16;

pub(super) struct StoredRevision {
    pub image: Image,
    pub meta: PatchMeta,
}

#[derive(Default)]
pub(super) struct RevisionStore {
    revisions: BTreeMap<String, StoredRevision>,
    persist_workspace: Option<PathBuf>,
}

impl RevisionStore {
    pub(super) fn new(persist_workspace: Option<PathBuf>) -> Self {
        Self { revisions: BTreeMap::new(), persist_workspace }
    }

    pub(super) fn can_persist(&self) -> bool {
        self.persist_workspace.is_some()
    }

    fn ensure_can_insert(&self, rev: &ImageRevision) -> Result<(), String> {
        let id = rev.revision_id();
        if id.is_base() {
            return Err("empty patch set produces base revision (not stored as a patch revision)".into());
        }
        let key = id.to_id_string();
        if !self.revisions.contains_key(&key) && self.revisions.len() >= MAX_REVISIONS {
            return Err(format!(
                "in-memory revision limit reached ({MAX_REVISIONS}); call patch_drop first"
            ));
        }
        Ok(())
    }

    pub(super) fn resolve(&self, raw_id: &str) -> Result<Option<&StoredRevision>, String> {
        let id = RevisionId::from_str_id(raw_id).map_err(|e| e.to_string())?;
        if id.is_base() {
            return Ok(None);
        }
        let key = id.to_id_string();
        self.revisions
            .get(&key)
            .map(Some)
            .ok_or_else(|| format!("unknown in-memory revision_id {key}"))
    }

    pub(super) fn insert(&mut self, base_path: PathBuf, rev: ImageRevision) -> Result<&StoredRevision, String> {
        let id = rev.revision_id();
        if id.is_base() {
            return Err("empty patch set produces base revision (not stored as a patch revision)".into());
        }
        let key = id.to_id_string();
        if !self.revisions.contains_key(&key) {
            if self.revisions.len() >= MAX_REVISIONS {
                return Err(format!(
                    "in-memory revision limit reached ({MAX_REVISIONS}); call patch_drop first"
                ));
            }
            let meta = PatchMeta::from_revision(&rev);
            let image = Image::from_admitted(base_path, rev.into_admitted());
            self.revisions.insert(key.clone(), StoredRevision { image, meta });
        }
        Ok(self.revisions.get(&key).expect("inserted revision"))
    }

    pub(super) fn drop_revision(&mut self, raw_id: &str) -> Result<bool, String> {
        let id = RevisionId::from_str_id(raw_id).map_err(|e| e.to_string())?;
        if id.is_base() {
            return Err("cannot drop base revision".into());
        }
        Ok(self.revisions.remove(&id.to_id_string()).is_some())
    }
}

pub(super) fn peel_revision_id(arguments: &mut Value) -> Result<Option<String>, InvalidParams> {
    let Some(obj) = arguments.as_object_mut() else {
        return Ok(None);
    };
    match obj.remove("revision_id") {
        None => Ok(None),
        Some(Value::String(s)) if !s.is_empty() => Ok(Some(s)),
        Some(_) => Err(invalid("revision_id must be a nonempty string ('base' or 64 hex chars)")),
    }
}

pub(super) fn index_unavailable_note(active: Option<&Active<'_>>, meta: &PatchMeta) -> Option<String> {
    active.map(|a| meta.unavailable_note(&a.header().semantic_contract.sha1))
}

pub(super) fn rebind_overlay_for_meta(
    overlay: Option<&ir_index::overlay::Overlay>,
    base: &Image,
    meta: &PatchMeta,
) -> Result<Option<ir_workbench::workspace::patches::ReboundOverlay>, String> {
    let Some(ov) = overlay else {
        return Ok(None);
    };
    crate::patch::rebind_overlay(ov, base, meta, None).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InlineEdit {
    addr: String,
    original_hex: String,
    replacement_hex: String,
    #[serde(default)]
    label: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CreateArgs {
    edits: Vec<InlineEdit>,
    #[serde(default)]
    name: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ApplyArgs {
    #[serde(default)]
    base_revision_id: Option<String>,
    edits: Vec<InlineEdit>,
    #[serde(default)]
    name: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InspectArgs {
    revision_id: String,
    #[serde(default)]
    compare_revision_id: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DropArgs {
    revision_id: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EmptyArgs {}

fn decode_edits(raw: Vec<InlineEdit>) -> Result<PatchSet, String> {
    if raw.is_empty() {
        return Err("edits must be nonempty".into());
    }
    let mut parsed = Vec::with_capacity(raw.len());
    for item in raw {
        let addr = parse_hex_u64(&item.addr, "addr")?;
        let orig = decode_hex_bytes(&item.original_hex, "original_hex")?;
        let repl = decode_hex_bytes(&item.replacement_hex, "replacement_hex")?;
        parsed.push(PatchEdit::new(addr, orig, repl, item.label).map_err(|e| e.to_string())?);
    }
    PatchSet::sorted(parsed).map_err(|e| e.to_string())
}

fn affected_symbols(base: &Image, patches: &PatchSet) -> Vec<String> {
    let mut names = BTreeSet::new();
    for (addr, (name, size)) in base.symbols().functions() {
        if patches.overlaps(addr.pc, (*size).max(1)) {
            names.insert(name.clone());
        }
    }
    names.into_iter().take(64).collect()
}

fn validate_persist_target(
    store: &RevisionStore,
    name: Option<&str>,
) -> Result<Option<(PathBuf, String)>, String> {
    let Some(name) = name else {
        return Ok(None);
    };
    validate_patch_name(name)?;
    let Some(ws) = store.persist_workspace.as_deref() else {
        return Err("named patch persistence disabled (start MCP with --writable-patches and --project DIR/--overlay PATH, or --project + --writable-overlay); omit \"name\" to create an in-memory revision".into());
    };
    Ok(Some((ws.to_path_buf(), name.to_string())))
}

fn persist_revision(
    target: Option<(PathBuf, String)>,
    base: &Image,
    patches: &PatchSet,
) -> Result<bool, String> {
    let Some((ws, name)) = target else {
        return Ok(false);
    };
    let dest = ws.join(ir_workbench::workspace::patches::PATCHES_DIR).join(format!("{name}.json"));
    let is_gba_checkout = matches!(base.bytes(), ir_image::ImageBytes::Gba { symbols: Some(_), .. }) && base.path.is_dir();
    if crate::emit::same_file(&dest, &base.path)
        || (is_gba_checkout
            && (crate::emit::same_file(&dest, &base.path.join("pokeemerald.gba"))
                || crate::emit::same_file(&dest, &base.path.join("pokeemerald.elf"))))
    {
        return Err("refusing to overwrite the bound input image with a persisted patch file".into());
    }
    let file = PatchSetFile::from_patch_set(Some(name.clone()), base, patches);
    save_workspace_patch(&ws, &name, &file)?;
    Ok(true)
}

fn emit(context: &mut ToolContext<'_, '_, '_>, value: Value) -> Result<(), String> {
    let text = serde_json::to_string_pretty(&value).map_err(|e| e.to_string())?;
    writeln!(context.out, "{text}").map_err(|e| e.to_string())
}

pub(super) fn patch_create(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let CreateArgs { edits, name } = parse(arguments)?;
    let res = (|| {
        let persist_target = validate_persist_target(context.revisions, name.as_deref())?;
        let ps = decode_edits(edits)?;
        let rev = bound.image.with_patch_set(ps).map_err(|e| e.to_string())?;
        context.revisions.ensure_can_insert(&rev)?;
        let affected = affected_symbols(bound.image, rev.patches());
        let persisted = persist_revision(persist_target, bound.image, rev.patches())?;
        let base_path = bound.image.path.clone();
        let stored = context.revisions.insert(base_path, rev)?;
        let mut obj = stored.meta.json(index_unavailable_note(context.active.as_ref(), &stored.meta).as_deref());
        obj["format_version"] = json!(PATCH_SET_VERSION);
        obj["affected_symbols"] = json!(affected);
        obj["persisted"] = json!(persisted);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) fn patch_apply_inline(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let ApplyArgs { base_revision_id, edits, name } = parse(arguments)?;
    let res = (|| {
        let persist_target = validate_persist_target(context.revisions, name.as_deref())?;
        let parent_patches = match base_revision_id.as_deref() {
            None | Some("base") => PatchSet::empty(),
            Some(id) => {
                let Some(parent) = context.revisions.resolve(id)? else {
                    return Err(format!("unknown base_revision_id {id}"));
                };
                parent.meta.patches.clone()
            }
        };
        let delta = decode_edits(edits)?;
        let merged = parent_patches.compose(&delta).map_err(|e| e.to_string())?;
        let rev = bound.image.with_patch_set(merged).map_err(|e| e.to_string())?;
        context.revisions.ensure_can_insert(&rev)?;
        let affected = affected_symbols(bound.image, rev.patches());
        let persisted = persist_revision(persist_target, bound.image, rev.patches())?;
        let base_path = bound.image.path.clone();
        let stored = context.revisions.insert(base_path, rev)?;
        let mut obj = stored.meta.json(index_unavailable_note(context.active.as_ref(), &stored.meta).as_deref());
        obj["format_version"] = json!(PATCH_SET_VERSION);
        obj["parent_revision_id"] = json!(base_revision_id.unwrap_or_else(|| "base".into()));
        obj["affected_symbols"] = json!(affected);
        obj["persisted"] = json!(persisted);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) fn patch_list(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let EmptyArgs {} = parse(arguments)?;
    let items: Vec<Value> = context
        .revisions
        .revisions
        .values()
        .map(|stored| stored.meta.json(None))
        .collect();
    let payload = json!({
        "format_version": PATCH_SET_VERSION,
        "max_revisions": MAX_REVISIONS,
        "max_total_bytes": ir_image::MAX_PATCH_TOTAL_BYTES,
        "persist_enabled": context.revisions.can_persist(),
        "revisions": items,
    });
    Ok(emit(context, payload))
}

pub(super) fn patch_inspect(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let InspectArgs { revision_id, compare_revision_id } = parse(arguments)?;
    let res = (|| {
        let before = match compare_revision_id.as_deref() {
            None | Some("base") => PatchSet::empty(),
            Some(other) => context
                .revisions
                .resolve(other)?
                .map_or_else(PatchSet::empty, |r| r.meta.patches.clone()),
        };
        let Some(target_rev) = context.revisions.resolve(&revision_id)? else {
            let diff = diff_patch_sets(&before, &PatchSet::empty());
            return emit(context, json!({
                "revision_id": "base",
                "patched": false,
                "base_sha1": bound.image.digest(),
                "effective_sha1": bound.image.digest(),
                "edits": [],
                "diff": diff,
                "affected_symbols": [],
            }));
        };
        let edits: Vec<PatchEditFile> = target_rev
            .meta
            .patches
            .edits()
            .iter()
            .map(PatchEditFile::from_edit)
            .collect();
        let diff = diff_patch_sets(&before, &target_rev.meta.patches);
        let affected = affected_symbols(bound.image, &target_rev.meta.patches);
        let mut obj = target_rev.meta.json(index_unavailable_note(context.active.as_ref(), &target_rev.meta).as_deref());
        obj["edits"] = json!(edits);
        obj["diff"] = json!(diff);
        obj["affected_symbols"] = json!(affected);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) fn patch_drop(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let DropArgs { revision_id } = parse(arguments)?;
    let res = (|| {
        let removed = context.revisions.drop_revision(&revision_id)?;
        emit(context, json!({ "revision_id": revision_id, "dropped": removed }))
    })();
    Ok(res)
}
