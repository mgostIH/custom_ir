//! Image-backed rendering and function inspection tools (`inspect` and `slice`).
use std::io::Write;

use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use crate::format::Format as InspectFormat;
use crate::inspect::{bound as inspection, options::{Options as InspectOptions, View}, slice_view};
use super::{InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_number, present_string, selector};

#[derive(Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum InspectOutputFormat {
    #[default]
    Pseudo,
    Ir,
    Cfg,
}

#[derive(Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum SliceFormat {
    #[default]
    Text,
    Json,
    Pseudo,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Decompile {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default)]
    strict: bool,
    #[serde(default)]
    verbose: bool,
    #[serde(default)]
    smt_prune: bool,
    #[serde(default, deserialize_with = "present_string")]
    around_pc: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    blocks: Option<String>,
    #[serde(default, deserialize_with = "present_number")]
    radius_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    limit_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_string")]
    revision_id: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Export {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    revision_id: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Slice {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    direction: slice_view::Direction,
    seed: String,
    #[serde(default)]
    format: SliceFormat,
    #[serde(default)]
    strict_flat_memory: bool,
    #[serde(default)]
    full_memory: bool,
    #[serde(default, deserialize_with = "present_number")]
    radius_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    limit_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_string")]
    revision_id: Option<String>,
}

#[derive(Clone, Copy)]
pub(super) enum Kind { Decompile, Export, Cfg, Slice }

pub(super) fn inspect_target(mut arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let format = if let Some(args) = arguments.as_object_mut() {
        match args.remove("format") {
            None => InspectOutputFormat::Pseudo,
            Some(v) => serde_json::from_value(v).map_err(|e| invalid(format!("format: {e}")))?,
        }
    } else {
        return Err(invalid("expected an object"));
    };
    let kind = match format {
        InspectOutputFormat::Pseudo => Kind::Decompile,
        InspectOutputFormat::Ir => Kind::Export,
        InspectOutputFormat::Cfg => Kind::Cfg,
    };
    run(kind, arguments, context)
}

fn inspect_options(kind: Kind, mut arguments: Value) -> Result<(String, InspectOptions, Option<String>), InvalidParams> {
    fn take<T: DeserializeOwned>(args: &mut serde_json::Map<String, Value>, key: &str) -> Result<Option<T>, InvalidParams> {
        args.remove(key).map(serde_json::from_value).transpose().map_err(|e| invalid(format!("{key}: {e}")))
    }
    let args = arguments.as_object_mut().ok_or_else(|| invalid("expected an object"))?;
    if args.contains_key("target") && args.contains_key("selector") {
        return Err(invalid("pass either 'target' or 'selector', not both"));
    }
    if let Some(raw) = args.get("revision_id")
        && raw.as_str().is_none_or(str::is_empty)
    {
        return Err(invalid("revision_id must be a nonempty string: 'base', a full ID or a unique prefix of at least 8 hex digits"));
    }
    let max_functions = take::<usize>(args, "max_functions")?;
    let root_only = take::<bool>(args, "root_only")?;
    let assume_default_mxcsr = take(args, "assume_default_mxcsr")?.unwrap_or(false);
    let assume_aligned_loads = take(args, "assume_aligned_loads")?.unwrap_or(false);
    let view = take::<String>(args, "view")?;
    let view = view.as_deref().map(View::parse).transpose().map_err(invalid)?;
    let mem2reg = take(args, "mem2reg")?.unwrap_or(false);
    let (target, mut options, rev_id) = match kind {
        Kind::Decompile => {
            let Decompile { target, strict, verbose, smt_prune, around_pc, blocks, radius_blocks, limit_blocks, revision_id } = parse(arguments)?;
            if strict && smt_prune { return Err(invalid("smt_prune cannot be combined with strict")); }
            if around_pc.is_some() && blocks.is_some() {
                return Err(invalid("around_pc and blocks are mutually exclusive"));
            }
            if radius_blocks.is_some() && around_pc.is_none() {
                return Err(invalid("radius_blocks requires around_pc"));
            }
            if limit_blocks == Some(0) {
                return Err(invalid("limit_blocks must be positive"));
            }
            let mut options = InspectOptions::bound(InspectFormat::Pseudo, assume_default_mxcsr, assume_aligned_loads);
            options.pseudo_strict = strict;
            options.verbose = verbose;
            options.smt_prune = smt_prune;
            if let Some(raw) = around_pc {
                options.around_pc = Some(ir_index::overlay::PcSelector::parse(&raw)
                    .ok_or_else(|| invalid(format!("invalid hexadecimal around_pc {raw:?}; expected 0xPC[/ctxN]")))?);
            }
            if let Some(raw) = blocks {
                let mut set = std::collections::BTreeSet::new();
                for part in raw.split(',') {
                    let trimmed = part.trim();
                    let digits = trimmed.strip_prefix("bb").unwrap_or(trimmed);
                    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(invalid(format!("invalid block ID {trimmed:?} in blocks; expected bbN,bbM,...")));
                    }
                    let id = digits.parse::<usize>().map_err(|_| invalid(format!("block ID {trimmed:?} out of range")))?;
                    set.insert(id);
                }
                if set.is_empty() { return Err(invalid("blocks requires at least one block ID")); }
                options.window_blocks = Some(set);
            }
            options.window_radius = radius_blocks;
            options.window_limit = limit_blocks;
            (target, options, revision_id)
        }
        Kind::Export | Kind::Cfg => {
            let Export { target, revision_id } = parse(arguments)?;
            (target, InspectOptions::bound(InspectFormat::IrJson, assume_default_mxcsr, assume_aligned_loads), revision_id)
        }
        Kind::Slice => {
            let Slice { target, direction, seed, format, strict_flat_memory, full_memory, radius_blocks, limit_blocks, revision_id } = parse(arguments)?;
            selector(&seed)?;
            if mem2reg && (strict_flat_memory || full_memory) {
                return Err(invalid("mem2reg requires ABI-private locals and normal memory"));
            }
            if limit_blocks == Some(0) {
                return Err(invalid("limit_blocks must be positive"));
            }
            if (radius_blocks.is_some() || limit_blocks.is_some()) && !matches!(format, SliceFormat::Pseudo) {
                return Err(invalid("radius_blocks and limit_blocks require format='pseudo'"));
            }
            let mut query = slice_view::Query::new(direction, seed).map_err(invalid)?;
            query.strict_flat_memory = strict_flat_memory;
            query.full_memory = full_memory;
            let format = match format {
                SliceFormat::Text => InspectFormat::Text,
                SliceFormat::Json => InspectFormat::Json,
                SliceFormat::Pseudo => InspectFormat::Pseudo,
            };
            let mut options = InspectOptions::bound(format, assume_default_mxcsr, assume_aligned_loads);
            options.direction_slice = Some(query);
            options.window_radius = radius_blocks;
            options.window_limit = limit_blocks;
            (target, options, revision_id)
        }
    };
    if rev_id.as_deref() == Some("") {
        return Err(invalid("revision_id must be a nonempty string: 'base', a full ID or a unique prefix of at least 8 hex digits"));
    }
    if let Some(max) = max_functions {
        if !(1..=options.limits.max_functions).contains(&max) {
            return Err(invalid(format!("max_functions must be in 1..={}", options.limits.max_functions)));
        }
        options.limits.max_functions = max;
        options.index.max_functions_explicit = true;
    }
    if let Some(root_only) = root_only { options.root_only = root_only; }
    options.view = View::resolve(view, mem2reg, options.pseudo_strict).map_err(invalid)?;
    Ok((function_target(target)?, options, rev_id))
}

fn summarize_cfg(ir_json_bytes: &[u8]) -> Result<Value, String> {
    let doc: Value = serde_json::from_slice(ir_json_bytes)
        .map_err(|e| format!("failed to parse lifted IR JSON for cfg summary: {e}"))?;
    let functions = doc["functions"].as_array()
        .ok_or_else(|| "lifted IR JSON missing functions array".to_owned())?;
    let mut summaries = Vec::with_capacity(functions.len());
    for f in functions {
        let empty = Vec::new();
        let blocks_raw = f["blocks"].as_array().unwrap_or(&empty);
        let mut edge_count = 0usize;
        let mut blocks = Vec::with_capacity(blocks_raw.len());
        for bb in blocks_raw {
            let term = &bb["terminator"];
            let op = term["op"].as_str().unwrap_or("unknown");
            let mut successors = Vec::new();
            let mut push_edge = |key: &str| {
                if let Some(id) = term[key]["block"].as_u64() {
                    successors.push(id as u32);
                }
            };
            match op {
                "jump" => push_edge("edge"),
                "branch_if" => {
                    push_edge("yes");
                    push_edge("no");
                }
                "call" => push_edge("continuation"),
                _ => {}
            }
            edge_count += successors.len();
            blocks.push(json!({
                "id": bb["id"],
                "inst_count": bb["instructions"].as_array().map_or(0, Vec::len),
                "terminator": op,
                "successors": successors,
            }));
        }
        summaries.push(json!({
            "name": f["name"],
            "entry": f["entry"],
            "entry_block": f["entry_block"],
            "block_count": blocks.len(),
            "edge_count": edge_count,
            "blocks": blocks,
        }));
    }
    if summaries.len() == 1 {
        Ok(summaries.pop().expect("single summary"))
    } else {
        Ok(json!({ "functions": summaries }))
    }
}

pub(super) fn run(kind: Kind, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, project, overlay, trace, out, spec, revisions, index_metadata, patch_meta, .. } = context;
    let (target, options, rev_id) = inspect_options(kind, arguments)?;
    let cfg_mode = matches!(kind, Kind::Cfg);
    let mut cfg_buf = Vec::new();
    let res = spec.target(bound.map(|bound| bound.image)).map_err(str::to_owned).and_then(|image| {
        enum Out<'a> { Bounded(&'a mut super::Bounded), Buf(&'a mut Vec<u8>) }
        impl Write for Out<'_> {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                match self { Self::Bounded(b) => b.write(bytes), Self::Buf(v) => v.write(bytes) }
            }
            fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
        }
        let mut sink = if cfg_mode { Out::Buf(&mut cfg_buf) } else { Out::Bounded(out) };
        if let Some(raw_rev) = rev_id.as_deref()
            && let Some(stored) = revisions.resolve(raw_rev)?
        {
            let index_note = super::patch::index_unavailable_note(active.as_ref(), &stored.meta);
            let target_bounds = ir_index::overlay::PcSelector::parse(&target)
                .map(|sel| sel.pc)
                .or_else(|| {
                    image.symbols().functions().iter().find_map(|(addr, (name, _))| {
                        (name == &target).then_some(addr.pc)
                    })
                })
                .and_then(|pc| {
                    image
                        .executable()
                        .scopes()
                        .iter()
                        .filter(|&&(_, s, e)| e > s && pc >= s && pc < e)
                        .map(|&(_, s, e)| (s, e))
                        .min_by_key(|&(s, e)| e - s)
                        .or_else(|| {
                            image.symbols().functions().iter().find_map(|(addr, (_, sz))| {
                                let e = addr.pc.saturating_add(*sz);
                                (*sz > 0 && pc >= addr.pc && pc < e).then_some((addr.pc, e))
                            })
                        })
                });
            let rebound = super::patch::rebind_overlay_for_meta(overlay.value.as_ref(), image, &stored.meta, target_bounds)?;
            let mut meta_json = stored.meta.json(index_note.as_deref());
            if let Some(r) = &rebound {
                meta_json["overlay_dirty_functions"] = serde_json::json!(r.patched_functions);
                meta_json["overlay_dirty_sites"] = serde_json::json!(r.patched_sites);
                meta_json["overlay_dirty_globals"] = serde_json::json!(r.patched_globals);
                meta_json["overlay_body_coverage"] = serde_json::json!(if target_bounds.is_some() { "bounded" } else { "unknown" });
            }
            *index_metadata = false;
            *patch_meta = Some(meta_json);
            let resources = inspection::Resources {
                index: None,
                project: None,
                overlay: rebound.as_ref().map(|r| &r.overlay),
                trace: None,
                receipts: None,
            };
            return inspection::render(&mut sink, &stored.image, None, &target, options, resources);
        }
        let mut resources = inspection::Resources {
            index: None, project: *project,
            overlay: overlay.value.as_ref(), trace: *trace,
            receipts: bound.and_then(|b| b.receipts.map(|r| &r.checked)),
        };
        if let Some(active) = active {
            if !active.is_bound() {
                *index_metadata = false;
                return Err(super::INDEPENDENT_REJECT.into());
            }
            image.check_index(active.header())?;
            if !options.directional_or_specialized() {
                if active.callees.is_none() {
                    let snapshot = active.report_snapshot()?;
                    let header = &snapshot.header;
                    active.callees = Some(ir_report::brief::CalleeIndex::from_snapshot(
                        snapshot, image.digest(), &header.semantic_contract.isa, &header.semantic_contract.abi)?);
                }
                resources.index = active.callees.as_ref();
            }
            return match &mut active.archive {
                super::Archive::Bound(pinned) => pinned.with_session(|session| {
                    inspection::render(&mut sink, image, Some(session), &target, options, resources)
                }),
                super::Archive::Independent(_) => Err(super::INDEPENDENT_REJECT.into()),
            };
        }
        inspection::render(&mut sink, image, None, &target, options, resources)
    });
    if !cfg_mode {
        return Ok(res);
    }
    Ok(res.and_then(|()| {
        let summary = summarize_cfg(&cfg_buf)?;
        serde_json::to_writer(&mut *out, &summary).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())
    }))
}
