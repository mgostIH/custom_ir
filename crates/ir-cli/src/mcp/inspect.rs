//! Image-backed rendering and function inspection tools.
use std::collections::BTreeMap;
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::Value;
use crate::{eval, format::{Format as InspectFormat, IrFormat}};
use crate::inspect::{bound as inspection, options::{Options as InspectOptions, View}, slice_view};
use super::{InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_number, present_string, selector};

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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Specialize {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default)]
    regs: BTreeMap<String, eval::Literal>,
    #[serde(default)]
    format: IrFormat,
    #[serde(default)]
    include_initial_data: bool,
    #[serde(default)]
    closed_image: bool,
    #[serde(default)]
    inline_leaves: bool,
    #[serde(default)]
    probe: bool,
    #[serde(default)]
    saturate: bool,
    #[serde(default)]
    smt_prune: bool,
    #[serde(default)]
    strict: bool,
    #[serde(default)]
    verbose: bool,
    #[serde(default, deserialize_with = "present_string")]
    revision_id: Option<String>,
}


#[derive(Clone, Copy)]
pub(super) enum Kind { Decompile, Export, Slice, Specialize }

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
        return Err(invalid("revision_id must be a nonempty string ('base' or 64 hex chars)"));
    }
    let max_functions = take::<usize>(args, "max_functions")?;
    let root_only = take::<bool>(args, "root_only")?;
    let assume_default_mxcsr = take(args, "assume_default_mxcsr")?.unwrap_or(false);
    let assume_aligned_loads = take(args, "assume_aligned_loads")?.unwrap_or(false);
    let (view, mem2reg) = if matches!(kind, Kind::Specialize) { (None, false) } else {
        let view = take::<String>(args, "view")?;
        (view.as_deref().map(View::parse).transpose().map_err(invalid)?, take(args, "mem2reg")?.unwrap_or(false))
    };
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
            if radius_blocks.is_some() && around_pc.is_none() {
                return Err(invalid("radius_blocks requires around_pc"));
            }
            let mut options = InspectOptions::bound(InspectFormat::Pseudo, assume_default_mxcsr, assume_aligned_loads);
            options.pseudo_strict = strict;
            options.verbose = verbose;
            options.smt_prune = smt_prune;
            if let Some(raw) = around_pc {
                options.around_pc = Some(ir_index::overlay::PcSelector::parse(&raw)
                    .ok_or_else(|| invalid(format!("invalid hexadecimal around_pc {raw:?}")))?);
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
        Kind::Export => {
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
        Kind::Specialize => {
            let Specialize { target, regs, format, include_initial_data, verbose, strict, closed_image,
                inline_leaves, saturate, probe, smt_prune, revision_id } = parse(arguments)?;
            if strict && (!matches!(format, IrFormat::Pseudo) || smt_prune) {
                return Err(invalid("strict requires pseudo format without smt_prune"));
            }
            if verbose && !matches!(format, IrFormat::Pseudo) { return Err(invalid("verbose requires pseudo format")); }
            if smt_prune && !matches!(format, IrFormat::Pseudo) { return Err(invalid("smt_prune requires pseudo format")); }
            if regs.len() > eval::MAX_REGS { return Err(invalid(format!("at most {} bindings", eval::MAX_REGS))); }
            if inline_leaves && !closed_image { return Err(invalid("inline_leaves requires closed_image")); }
            let mut options = InspectOptions::bound(format.into(), assume_default_mxcsr, assume_aligned_loads);
            options.verbose = verbose;
            options.pseudo_strict = strict;
            options.specialize.requested = true;
            options.specialize.inline_leaves = inline_leaves;
            options.specialize.probe = probe;
            options.specialize.include_initial_data = include_initial_data;
            options.specialize.closed_image = closed_image;
            options.specialize.saturate = saturate;
            options.smt_prune = smt_prune;
            for (reg, literal) in regs {
                let literal = literal.into_spelling();
                selector(&reg)?;
                selector(&literal)?;
                options.specialize.add_owned(reg, literal).map_err(invalid)?;
            }
            (target, options, revision_id)
        }
    };
    if rev_id.as_deref() == Some("") {
        return Err(invalid("revision_id must be a nonempty string ('base' or 64 hex chars)"));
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

pub(super) fn run(kind: Kind, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, project, overlay, trace, out, spec, revisions, index_metadata, patch_meta, .. } = context;
    let (target, options, rev_id) = inspect_options(kind, arguments)?;
    Ok(spec.target(bound.map(|bound| bound.image)).map_err(str::to_owned).and_then(|image| {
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
            return inspection::render(out, &stored.image, None, &target, options, resources);
        }
        let mut resources = inspection::Resources {
            index: None, project: *project,
            overlay: overlay.value.as_ref(), trace: *trace,
            receipts: bound.and_then(|b| b.receipts.map(|r| &r.checked)),
        };
        if let Some(active) = active {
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
                    inspection::render(out, image, Some(session), &target, options, resources)
                }),
                super::Archive::Independent(_) | super::Archive::PieRuntime(_) => {
                    Err(super::INDEPENDENT_REJECT.into())
                }
            };
        }
        inspection::render(out, image, None, &target, options, resources)
    }))
}
