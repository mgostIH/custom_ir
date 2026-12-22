//! Image-backed rendering and function inspection tools.
use std::collections::BTreeMap;
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::Value;
use crate::format::TextFormat as Format;
use crate::{eval, format::{Format as InspectFormat, IrFormat}};
use crate::inspect::{bound as inspection, options::{Options as InspectOptions, View}, slice_view};
use super::{FunctionTarget, InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_string, selector};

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
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Slice {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    direction: slice_view::Direction,
    seed: String,
    #[serde(default)]
    format: Format,
    #[serde(default)]
    strict_flat_memory: bool,
    #[serde(default)]
    full_memory: bool,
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
}


#[derive(Clone, Copy)]
pub(super) enum Kind { Decompile, Export, Slice, Specialize }

fn inspect_options(kind: Kind, mut arguments: Value) -> Result<(String, InspectOptions), InvalidParams> {
    fn take<T: DeserializeOwned>(args: &mut serde_json::Map<String, Value>, key: &str) -> Result<Option<T>, InvalidParams> {
        args.remove(key).map(serde_json::from_value).transpose().map_err(|e| invalid(format!("{key}: {e}")))
    }
    let args = arguments.as_object_mut().ok_or_else(|| invalid("expected an object"))?;
    let max_functions = take::<usize>(args, "max_functions")?;
    let root_only = take::<bool>(args, "root_only")?;
    let assume_default_mxcsr = take(args, "assume_default_mxcsr")?.unwrap_or(false);
    let assume_aligned_loads = take(args, "assume_aligned_loads")?.unwrap_or(false);
    let (view, mem2reg) = if matches!(kind, Kind::Specialize) { (None, false) } else {
        let view = take::<String>(args, "view")?;
        (view.as_deref().map(View::parse).transpose().map_err(invalid)?, take(args, "mem2reg")?.unwrap_or(false))
    };
    let (target, mut options) = match kind {
        Kind::Decompile => {
            let Decompile { target, strict, verbose, smt_prune } = parse(arguments)?;
            if strict && smt_prune { return Err(invalid("smt_prune cannot be combined with strict")); }
            let mut options = InspectOptions::bound(InspectFormat::Pseudo, assume_default_mxcsr, assume_aligned_loads);
            options.pseudo_strict = strict;
            options.verbose = verbose;
            options.smt_prune = smt_prune;
            (target, options)
        }
        Kind::Export => {
            let FunctionTarget { target } = parse(arguments)?;
            (target, InspectOptions::bound(InspectFormat::IrJson, assume_default_mxcsr, assume_aligned_loads))
        }
        Kind::Slice => {
            let Slice { target, direction, seed, format, strict_flat_memory, full_memory } = parse(arguments)?;
            selector(&seed)?;
            if mem2reg && (strict_flat_memory || full_memory) {
                return Err(invalid("mem2reg requires ABI-private locals and normal memory"));
            }
            let mut query = slice_view::Query::new(direction, seed).map_err(invalid)?;
            query.strict_flat_memory = strict_flat_memory;
            query.full_memory = full_memory;
            let format = if format == Format::Json { InspectFormat::Json } else { InspectFormat::Text };
            let mut options = InspectOptions::bound(format, assume_default_mxcsr, assume_aligned_loads);
            options.direction_slice = Some(query);
            (target, options)
        }
        Kind::Specialize => {
            let Specialize { target, regs, format, include_initial_data, verbose, strict, closed_image,
                inline_leaves, saturate, probe, smt_prune } = parse(arguments)?;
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
            (target, options)
        }
    };
    if let Some(max) = max_functions {
        if !(1..=options.limits.max_functions).contains(&max) {
            return Err(invalid(format!("max_functions must be in 1..={}", options.limits.max_functions)));
        }
        options.limits.max_functions = max;
        options.index.max_functions_explicit = true;
    }
    if let Some(root_only) = root_only { options.root_only = root_only; }
    options.view = View::resolve(view, mem2reg, options.pseudo_strict).map_err(invalid)?;
    Ok((function_target(target)?, options))
}

pub(super) fn run(kind: Kind, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, bound, project, overlay, trace, out, spec, .. } = context;
    let (target, options) = inspect_options(kind, arguments)?;
    Ok(spec.target(bound.map(|bound| bound.image)).map_err(str::to_owned).and_then(|image| {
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
