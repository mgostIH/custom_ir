//! Bounded, startup-capability-gated in-memory `ImageRevision` store for MCP.
//!
//! Zero request-supplied filesystem paths are accepted. Revisions live in memory
//! (max 16 revisions, max 64 KiB total patch bytes each) and persist to
//! `<workspace>/patches/<name>.json` ONLY when `--writable-patches` (or
//! `--project` + `--writable-overlay`) was explicitly enabled at startup.
use std::{
    collections::BTreeMap,
    io::Write,
    path::PathBuf,
};

use ir_image::{ImageRevision, PatchEdit, PatchSet, RevisionId};
use ir_workbench::workspace::patches::{
    PATCH_SET_VERSION, PatchEditFile, PatchSetFile, decode_hex_bytes, diff_patch_sets,
    list_workspace_patches_tolerant, load_workspace_patch, parse_hex_u64, save_workspace_patch_mode,
    validate_patch_name,
};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{image_bytes::Image, patch::{PatchMeta, affected_symbols_summary}};

use super::{Active, InvalidParams, ToolContext, ToolResult, invalid, parse};

pub(super) const MAX_REVISIONS: usize = 16;
const MAX_GDB_ARGV_EDIT_BYTES: usize = 16 * 1024;

pub(super) struct StoredRevision {
    pub image: Image,
    pub meta: PatchMeta,
    pub name: Option<String>,
}

#[derive(Default)]
pub(super) struct RevisionStore {
    revisions: BTreeMap<String, StoredRevision>,
    workspace_dir: Option<PathBuf>,
    persist_workspace: Option<PathBuf>,
    pub(super) startup_skipped: Vec<(String, String)>,
}

impl RevisionStore {
    pub(super) fn new(workspace_dir: Option<PathBuf>, persist_workspace: Option<PathBuf>) -> Self {
        Self {
            revisions: BTreeMap::new(),
            workspace_dir,
            persist_workspace,
            startup_skipped: Vec::new(),
        }
    }

    pub(super) fn load_matching_workspace_patches(&mut self, base: &Image) {
        let Some(ws) = self.workspace_dir.clone() else {
            return;
        };
        let list = match list_workspace_patches_tolerant(&ws) {
            Ok(l) => l,
            Err(err) => {
                self.startup_skipped.push(("<workspace>/patches".into(), err));
                return;
            }
        };
        let (entries, skipped) = (list.entries, list.skipped);
        self.startup_skipped.extend(skipped);
        for (name, file) in entries {
            if self.revisions.len() >= MAX_REVISIONS {
                self.startup_skipped.push((
                    format!("{name}.json"),
                    format!("skipped at startup: in-memory revision limit ({MAX_REVISIONS}) reached"),
                ));
                continue;
            }
            match file.bind_and_apply(base) {
                Ok(rev) if !rev.revision_id().is_base() => {
                    let _ = self.insert_named(base.path.clone(), rev, Some(name));
                }
                Ok(_) => {}
                Err(err) => {
                    self.startup_skipped.push((format!("{name}.json"), err));
                }
            }
        }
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
        if raw_id == "base" {
            return Ok(None);
        }
        if let Ok(id) = RevisionId::from_str_id(raw_id) {
            if id.is_base() {
                return Ok(None);
            }
            let key = id.to_id_string();
            return self
                .revisions
                .get(&key)
                .map(Some)
                .ok_or_else(|| format!("unknown in-memory revision_id {key}; use patch_list to find loaded revisions"));
        }
        // Also accept an unambiguous hex short_id prefix (at least 8 hex chars).
        let lowered = raw_id.to_ascii_lowercase();
        if lowered.len() >= 8 && lowered.len() < 64 && lowered.bytes().all(|b| b.is_ascii_hexdigit()) {
            let matches: Vec<&StoredRevision> = self
                .revisions
                .iter()
                .filter(|(k, _)| k.starts_with(&lowered))
                .map(|(_, v)| v)
                .collect();
            return match matches.as_slice() {
                [only] => Ok(Some(*only)),
                [] => Err(format!("unknown in-memory revision_id {raw_id}; use patch_list to find loaded revisions")),
                _ => Err(format!("ambiguous short revision_id {raw_id} ({} matches); use a full ID from patch_list", matches.len())),
            };
        }
        Err(format!("invalid revision_id {raw_id:?}: expected 'base', 64 hex chars, or an unambiguous 8+ hex char short_id"))
    }

    pub(super) fn assign_name(&mut self, key: &str, name: String) {
        for (k, entry) in &mut self.revisions {
            if k == key {
                entry.name = Some(name.clone());
            } else if entry.name.as_deref() == Some(name.as_str()) {
                entry.name = None;
            }
        }
    }

    pub(super) fn insert_named(
        &mut self,
        base_path: PathBuf,
        rev: ImageRevision,
        name: Option<String>,
    ) -> Result<&StoredRevision, String> {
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
            self.revisions.insert(key.clone(), StoredRevision { image, meta, name: None });
        }
        if let Some(new_name) = name {
            self.assign_name(&key, new_name);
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
        Some(_) => Err(invalid("revision_id must be a nonempty string: 'base', a full ID or a unique prefix of at least 8 hex digits")),
    }
}

pub(super) fn index_unavailable_note(active: Option<&Active<'_>>, meta: &PatchMeta) -> Option<String> {
    active.map(|a| meta.unavailable_note(&a.header().semantic_contract.sha1))
}

pub(super) fn rebind_overlay_for_meta(
    overlay: Option<&ir_index::overlay::Overlay>,
    base: &Image,
    meta: &PatchMeta,
    func_bounds: Option<(u64, u64)>,
) -> Result<Option<ir_workbench::workspace::patches::ReboundOverlay>, String> {
    let Some(ov) = overlay else {
        return Ok(None);
    };
    crate::patch::rebind_overlay(ov, base, meta, func_bounds).map(Some)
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
    #[serde(default)]
    overwrite: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ApplyArgs {
    #[serde(default)]
    base_revision_id: Option<String>,
    edits: Vec<InlineEdit>,
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    overwrite: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LoadArgs {
    name: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExportArgs {
    revision_id: String,
    name: String,
    #[serde(default)]
    overwrite: bool,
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
struct RevisionArgs {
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

fn validate_persist_target(
    store: &RevisionStore,
    name: Option<&str>,
) -> Result<Option<(PathBuf, String)>, String> {
    let Some(name) = name else {
        return Ok(None);
    };
    validate_patch_name(name)?;
    let Some(ws) = store.persist_workspace.as_deref() else {
        return Err("named patch persistence disabled; start MCP with --writable-patches and either --project DIR or --overlay FILE. For patch_create or patch_apply_inline, omit name to keep the revision in memory".into());
    };
    Ok(Some((ws.to_path_buf(), name.to_string())))
}

fn persist_revision(
    target: Option<(PathBuf, String)>,
    base: &Image,
    patches: &PatchSet,
    overwrite: bool,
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
    save_workspace_patch_mode(&ws, &name, &file, overwrite)?;
    Ok(true)
}

fn gdb_eligibility(base: &Image, patches: &PatchSet) -> (bool, String) {
    if let ir_image::ImageBytes::N64(n64) = base.bytes()
        && n64.order != ir_image::n64::ByteOrder::Z64
    {
        return (
            false,
            format!("GDB N64 attestation requires big-endian .z64 byte order (got {})", n64.order),
        );
    }
    if let Some(edit) = patches.edits().iter().find(|e| e.len() > MAX_GDB_ARGV_EDIT_BYTES) {
        return (
            false,
            format!(
                "edit at {:#x} ({}B) exceeds GDB CLI overlay limit ({MAX_GDB_ARGV_EDIT_BYTES}B)",
                edit.addr(),
                edit.len()
            ),
        );
    }
    let exec_spans = base.executable().ranges();
    for edit in patches.edits() {
        let addr = edit.addr();
        let len = edit.len() as u64;
        let Some(end) = addr.checked_add(len) else {
            return (false, format!("edit at {addr:#x} overflows address range"));
        };
        let in_code = exec_spans.iter().any(|r| addr >= r.start && end <= r.end);
        if !in_code {
            return (
                false,
                format!(
                    "edit at {addr:#x} ({len}B) touches non-executable/data span (apply via apply_revision on a live session instead of GDB re-attach overlay)"
                ),
            );
        }
        let file_backed = match base.bytes() {
            ir_image::ImageBytes::Pe(pe) => {
                let in_single_section = pe
                    .section_spans()
                    .into_iter()
                    .any(|(va, sz)| addr >= va && end <= va.saturating_add(sz));
                in_single_section
                    && pe
                        .file_offset_of(arch_common::StaticVa(addr))
                        .zip(pe.file_offset_of(arch_common::StaticVa(end - 1)))
                        .is_some_and(|(s, e)| e.0.checked_sub(s.0) == Some(len - 1))
            }
            ir_image::ImageBytes::Elf(elf) => elf
                .mappings()
                .into_iter()
                .any(|m| addr >= m.guest.pc && end <= m.guest.pc.saturating_add(m.len)),
            ir_image::ImageBytes::Gba { rom, .. } => {
                addr >= gba_image::ROM && end <= gba_image::ROM.saturating_add(rom.len() as u64)
            }
            ir_image::ImageBytes::N64(n64) => {
                let kr = n64.kernel_range();
                addr >= kr.start && end <= kr.end
            }
        };
        if !file_backed {
            return (
                false,
                format!(
                    "edit at {addr:#x} ({len}B) does not lie inside a single file-backed executable segment for GDB overlay"
                ),
            );
        }
    }
    (true, "all edits fit within file-backed executable spans and GDB CLI overlay limit".into())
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
    let CreateArgs { edits, name, overwrite } = parse(arguments)?;
    let res = (|| {
        let persist_target = validate_persist_target(context.revisions, name.as_deref())?;
        let ps = decode_edits(edits)?;
        let rev = bound.image.with_patch_set(ps).map_err(|e| e.to_string())?;
        context.revisions.ensure_can_insert(&rev)?;
        let sym = affected_symbols_summary(bound.image, rev.patches());
        let persisted = persist_revision(persist_target, bound.image, rev.patches(), overwrite)?;
        let base_path = bound.image.path.clone();
        let stored = context.revisions.insert_named(base_path, rev, name.clone())?;
        let mut obj = stored.meta.json(index_unavailable_note(context.active.as_ref(), &stored.meta).as_deref());
        obj["format_version"] = json!(PATCH_SET_VERSION);
        obj["affected_symbols"] = json!(sym.shown);
        obj["affected_symbols_total"] = json!(sym.total);
        obj["affected_symbols_omitted"] = json!(sym.omitted);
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
    let ApplyArgs { base_revision_id, edits, name, overwrite } = parse(arguments)?;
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
        let sym = affected_symbols_summary(bound.image, rev.patches());
        let persisted = persist_revision(persist_target, bound.image, rev.patches(), overwrite)?;
        let base_path = bound.image.path.clone();
        let stored = context.revisions.insert_named(base_path, rev, name.clone())?;
        let mut obj = stored.meta.json(index_unavailable_note(context.active.as_ref(), &stored.meta).as_deref());
        obj["format_version"] = json!(PATCH_SET_VERSION);
        obj["parent_revision_id"] = json!(base_revision_id.unwrap_or_else(|| "base".into()));
        obj["affected_symbols"] = json!(sym.shown);
        obj["affected_symbols_total"] = json!(sym.total);
        obj["affected_symbols_omitted"] = json!(sym.omitted);
        obj["persisted"] = json!(persisted);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) fn patch_load(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let LoadArgs { name } = parse(arguments)?;
    let res = (|| {
        validate_patch_name(&name)?;
        let Some(ws) = context.revisions.workspace_dir.clone() else {
            return Err("patch_load requires --project DIR or --overlay PATH at MCP startup".into());
        };
        let file = load_workspace_patch(&ws, &name)?;
        let rev = file.bind_and_apply(bound.image)?;
        context.revisions.ensure_can_insert(&rev)?;
        let sym = affected_symbols_summary(bound.image, rev.patches());
        let base_path = bound.image.path.clone();
        let stored = context.revisions.insert_named(base_path, rev, Some(name.clone()))?;
        let mut obj = stored.meta.json(index_unavailable_note(context.active.as_ref(), &stored.meta).as_deref());
        obj["format_version"] = json!(PATCH_SET_VERSION);
        obj["name"] = json!(name);
        obj["affected_symbols"] = json!(sym.shown);
        obj["affected_symbols_total"] = json!(sym.total);
        obj["affected_symbols_omitted"] = json!(sym.omitted);
        obj["loaded"] = json!(true);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) fn patch_export(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let ExportArgs { revision_id, name, overwrite } = parse(arguments)?;
    let res = (|| {
        let persist_target = validate_persist_target(context.revisions, Some(&name))?;
        let Some(stored) = context.revisions.resolve(&revision_id)? else {
            return Err("cannot export base revision as a patch file".into());
        };
        let rev_key = stored.meta.revision_id.to_id_string();
        let patches = stored.meta.patches.clone();
        let persisted = persist_revision(persist_target, bound.image, &patches, overwrite)?;
        context.revisions.assign_name(&rev_key, name.clone());
        emit(context, json!({
            "format_version": PATCH_SET_VERSION,
            "revision_id": rev_key,
            "name": name,
            "persisted": persisted,
        }))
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
        .map(|stored| {
            let mut obj = stored.meta.json(None);
            obj["name"] = json!(stored.name);
            obj
        })
        .collect();
    let skipped: Vec<Value> = context
        .revisions
        .startup_skipped
        .iter()
        .map(|(file, reason)| json!({"file": file, "reason": reason}))
        .collect();
    let payload = json!({
        "format_version": PATCH_SET_VERSION,
        "max_revisions": MAX_REVISIONS,
        "max_total_bytes": ir_image::MAX_PATCH_TOTAL_BYTES,
        "persist_enabled": context.revisions.can_persist(),
        "revisions": items,
        "startup_skipped": skipped,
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
            let (gdb_ok, gdb_reason) = gdb_eligibility(bound.image, &PatchSet::empty());
            return emit(context, json!({
                "revision_id": "base",
                "patched": false,
                "managed_revision_active": false,
                "base_sha1": bound.image.digest(),
                "effective_sha1": bound.image.digest(),
                "edits": [],
                "diff": diff,
                "affected_symbols": [],
                "affected_symbols_total": 0,
                "affected_symbols_omitted": 0,
                "gdb_reattach_eligible": gdb_ok,
                "max_gdb_argv_edit_bytes": MAX_GDB_ARGV_EDIT_BYTES,
                "gdb_eligibility_reason": gdb_reason,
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
        let sym = affected_symbols_summary(bound.image, &target_rev.meta.patches);
        let (gdb_ok, gdb_reason) = gdb_eligibility(bound.image, &target_rev.meta.patches);
        let mut obj = target_rev.meta.json(index_unavailable_note(context.active.as_ref(), &target_rev.meta).as_deref());
        obj["managed_revision_active"] = json!(true);
        obj["edits"] = json!(edits);
        obj["diff"] = json!(diff);
        obj["affected_symbols"] = json!(sym.shown);
        obj["affected_symbols_total"] = json!(sym.total);
        obj["affected_symbols_omitted"] = json!(sym.omitted);
        obj["gdb_reattach_eligible"] = json!(gdb_ok);
        obj["max_gdb_argv_edit_bytes"] = json!(MAX_GDB_ARGV_EDIT_BYTES);
        obj["gdb_eligibility_reason"] = json!(gdb_reason);
        emit(context, obj)
    })();
    Ok(res)
}

pub(super) const MAX_IMPACT_ROWS: usize = 4096;

// Byte cursors address the encoded single-member page, not an individual
// name or witness. Only the requested suffix window is buffered.
struct SkipBytes<'a> {
    remaining: usize,
    out: &'a mut super::Bounded,
}

impl Write for SkipBytes<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let skip = bytes.len().min(self.remaining);
        self.remaining -= skip;
        self.out.extend(&bytes[skip..]);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
}

fn impact_chunk(out: &mut super::Bounded, offset: usize) -> Result<(), String> {
    #[derive(serde::Serialize)]
    struct Chunk<'a> {
        chunk_offset: usize,
        chunk_total: usize,
        next_chunk_offset: Option<usize>,
        chunk: &'a str,
    }
    let cap = out.cap;
    let page = std::mem::replace(out, super::Bounded::new(cap));
    // Bounded::text removes a partial last scalar. An invalid first byte
    // means the caller supplied a cursor inside a UTF-8 scalar.
    let mut chunk = page.text();
    if chunk.is_empty() { return Err("chunk_offset must be a UTF-8 boundary within the member page".into()); }
    let total = offset + page.original_bytes;
    loop {
        let next = offset + chunk.len();
        let reply = Chunk {
            chunk_offset: offset, chunk_total: total, next_chunk_offset: (next < total).then_some(next), chunk,
        };
        serde_json::to_writer(&mut *out, &reply).map_err(|e| e.to_string())?;
        if out.original_bytes <= out.cap { return Ok(()); }
        // Account for escaping the page JSON inside the chunk envelope.
        let end = chunk.ceil_char_boundary(chunk.len() / 2);
        if end == 0 || end == chunk.len() { return Err("--max-output-bytes too small for a patch impact chunk".into()); }
        chunk = &chunk[..end];
        out.bytes.clear();
        out.original_bytes = 0;
    }
}

pub(super) fn patch_impact(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Args {
        revision_id: String,
        #[serde(default, deserialize_with = "super::present_string")]
        section: Option<String>,
        #[serde(default, deserialize_with = "super::present_number")]
        offset: Option<usize>,
        #[serde(default, deserialize_with = "super::present_number")]
        limit: Option<usize>,
        #[serde(default, deserialize_with = "super::present_number")]
        member_offset: Option<usize>,
        #[serde(default, deserialize_with = "super::present_number")]
        member_limit: Option<usize>,
        #[serde(default, deserialize_with = "super::present_number")]
        chunk_offset: Option<usize>,
    }
    let Args { revision_id, section, offset, limit, member_offset, member_limit, chunk_offset } = parse(arguments)?;
    let mut members = (member_offset.is_some() || member_limit.is_some())
        .then_some((member_offset.unwrap_or_default(), member_limit.unwrap_or(MAX_IMPACT_ROWS)));
    let paged = section.is_some() || offset.is_some() || limit.is_some() || members.is_some();
    let offset = offset.unwrap_or_default();
    for (name, value) in [("limit", limit), ("member_limit", member_limit)] {
        if value.is_some_and(|n| !(1..=MAX_IMPACT_ROWS).contains(&n)) {
            return Err(invalid(format!("patch_impact {name} must be 1..={MAX_IMPACT_ROWS}")));
        }
    }
    Ok((|| {
        let base = context.spec.target(context.bound)?.image;
        let active = context.spec.index(context.active)?;
        let revision = context.revisions.resolve(&revision_id)?;
        let empty = PatchSet::empty();
        let (image, patches) = revision.map_or((base, &empty), |r| (&r.image, &r.meta.patches));
        active.with_bound_session(|session| {
            let report = crate::patch::impact(base, image, patches, session.report_snapshot()?)?;
            if let Some(at) = chunk_offset {
                let mut sink = SkipBytes { remaining: at, out: &mut context.out };
                report.write_page(section.as_deref(), offset, 1, Some((member_offset.unwrap_or_default(), 1)), &mut sink)?;
                return impact_chunk(&mut context.out, at);
            }
            if !paged {
                report.write_json(&mut context.out)?;
                if context.out.original_bytes <= context.cap { return Ok(()); }
            }
            // The generic output cap is byte-based. Never return a prefix
            // of a JSON document, even for the default (unpaged) request.
            let mut rows = limit.unwrap_or(128);
            loop {
                context.out = super::Bounded::new(context.cap);
                let count = report.write_page(section.as_deref(), offset, rows, members, &mut context.out)?;
                if context.out.original_bytes <= context.cap { return Ok(()); }
                if count > 1 {
                    if let Some((_, size)) = &mut members { *size = count / 2; }
                    else { rows = count / 2; }
                } else if count == 1 && members.is_none() {
                    members = Some((0, MAX_IMPACT_ROWS));
                } else {
                    return impact_chunk(&mut context.out, 0);
                }
            }
        })?
    })())
}

pub(super) fn patch_drop(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let _bound = match context.spec.target(context.bound) {
        Ok(b) => b,
        Err(msg) => return Ok(Err(msg.into())),
    };
    let RevisionArgs { revision_id } = parse(arguments)?;
    let res = (|| {
        let removed = context.revisions.drop_revision(&revision_id)?;
        emit(context, json!({ "revision_id": revision_id, "dropped": removed }))
    })();
    Ok(res)
}
