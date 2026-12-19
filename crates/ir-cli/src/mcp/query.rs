//! Bound index queries and their transport argument validation.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use ir_index::{QueryFormat, QueryPresentation, QueryRequest, driver::IndexOptions};
use super::{FunctionTarget, InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_number, present_string, selector};

pub(super) use ir_index::{FILTERED_QUERY_OPTIONS as QUERY_OPTIONS, MAX_QUERY_HOPS as MAX_HOPS, MAX_TOUCH_LANDMARKS as MAX_LANDMARKS};

impl From<Format> for QueryFormat {
    fn from(format: Format) -> Self {
        match format { Format::Text => Self::Text, Format::Json => Self::Json }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Find { pattern: String, #[serde(default)] json: bool }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Function {
    #[serde(default, alias = "target", deserialize_with = "present_string")]
    selector: Option<String>,
    #[serde(default)]
    format: Format,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OpenBreakdown {
    #[serde(default)]
    by_loss: bool,
    #[serde(default)]
    format: Format,
    #[serde(default, deserialize_with = "present_number")]
    witness_limit: Option<usize>,
    #[serde(default)]
    all_witnesses: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    option: String,
    #[serde(default)]
    include_local: bool,
    #[serde(default)]
    open_only: bool,
    #[serde(default, deserialize_with = "present_number")]
    max_depth: Option<usize>,
    #[serde(default)]
    include_possible: bool,
    #[serde(default)]
    selector_breakdown: bool,
    #[serde(default)]
    reads_only: bool,
    #[serde(default)]
    writes_only: bool,
    #[serde(default, deserialize_with = "present_string")]
    offset: Option<String>,
    #[serde(default)]
    by_loss: bool,
    #[serde(default, deserialize_with = "present_string")]
    arg: Option<String>,
    #[serde(default)]
    format: Format,
    #[serde(default, deserialize_with = "present_number")]
    witness_limit: Option<usize>,
    #[serde(default)]
    all_witnesses: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fields {
    selector: String,
    #[serde(default, deserialize_with = "present_string")]
    offset: Option<String>,
    #[serde(default)]
    writes_only: bool,
    #[serde(default)]
    reads_only: bool,
    #[serde(default)]
    format: Format,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Layout {
    selector: String,
    #[serde(default)]
    format: Format,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Touches {
    landmarks: Vec<String>,
    #[serde(default, deserialize_with = "present_number")]
    hops: Option<usize>,
    #[serde(default)]
    format: Format,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FieldDeps {
    selector: String,
    #[serde(default, deserialize_with = "present_string")]
    offset: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    direction: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    effect: Option<String>,
    #[serde(default, deserialize_with = "present_number")]
    hops: Option<usize>,
    #[serde(default)]
    format: Format,
}

fn query_witness_limit(limit: Option<usize>, all: bool) -> Result<Option<usize>, InvalidParams> {
    if all && limit.is_some() { return Err(invalid("witness_limit and all_witnesses are mutually exclusive")); }
    Ok(if all { Some(usize::MAX) } else { limit })
}

fn run_query(context: &mut ToolContext<'_, '_, '_>, option: &str, arg: Option<&str>, format: Format, witness_limit: Option<usize>,
    by_loss: bool,
) -> Result<(), String> {
    let ToolContext { active, out, overlay, trace, project, spec, .. } = context;
    spec.with_index(active, |active| active.session.query_with_presentation(option, arg, &mut *out, QueryPresentation {
        hardware: crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa),
        json: format == Format::Json, overlay: overlay.value.as_ref(), trace: trace.map(|t| t.trace), witness_limit, by_loss,
        project: project.map(|(loaded, _)| *loaded),
    }))
}

fn run_index_query(context: &mut ToolContext<'_, '_, '_>, options: IndexOptions) -> Result<(), String> {
    let ToolContext { active, out, overlay, trace, project, spec, .. } = context;
    spec.with_index(active, |active| {
        let hardware = crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa);
        options.run_bound_query(&mut active.session, out, hardware, None,
            overlay.value.as_ref(), trace.map(|t| t.trace), project.map(|(loaded, _)| *loaded))
    })
}

pub(super) fn index_stats(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Stats {
        #[serde(default)]
        format: Format,
        #[serde(default, deserialize_with = "present_number")]
        top_globals: Option<usize>,
    }
    let Stats { top_globals, format } = parse(arguments)?;
    let request = QueryRequest::Stats { top_globals, format: format.into() };
    Ok(run_index_query(context, IndexOptions::try_from(request).map_err(invalid)?))
}

pub(super) fn query_field_deps(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let f: FieldDeps = parse(arguments)?;
    selector(&f.selector)?;
    let request = QueryRequest::FieldDeps { selector: f.selector, offset: f.offset, direction: f.direction,
        effect: f.effect, hops: f.hops, format: f.format.into() };
    Ok(run_index_query(context, IndexOptions::try_from(request).map_err(invalid)?))
}

pub(super) fn query_field_accesses(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let f: Fields = parse(arguments)?;
    selector(&f.selector)?;
    let request = QueryRequest::FieldAccesses { selector: f.selector, offset: f.offset, reads_only: f.reads_only,
        writes_only: f.writes_only, format: f.format.into() };
    Ok(run_index_query(context, IndexOptions::try_from(request).map_err(invalid)?))
}

pub(super) fn query_layout(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let l: Layout = parse(arguments)?;
    selector(&l.selector)?;
    let request = QueryRequest::Layout { selector: l.selector, format: l.format.into() };
    Ok(run_index_query(context, IndexOptions::try_from(request).map_err(invalid)?))
}

pub(super) fn find_symbols(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Find { pattern, json } = parse(arguments)?;
    Ok(run_query(context, "--find", Some(&pattern), if json { Format::Json } else { Format::Text }, None, false))
}

pub(super) fn query_function(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Function { selector, format } = parse(arguments)?;
    Ok(run_query(context, "--function", Some(&function_target(selector)?), format, None, false))
}

pub(super) fn query_call_sites(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let FunctionTarget { target } = parse(arguments)?;
    Ok(run_query(context, "--call-sites", Some(&function_target(target)?), Format::Json, None, false))
}

pub(super) fn open_breakdown(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let OpenBreakdown { format, witness_limit, all_witnesses, by_loss } = parse(arguments)?;
    Ok(run_query(context, "--open-breakdown", None, format, query_witness_limit(witness_limit, all_witnesses)?, by_loss))
}

pub(super) fn index_scorecard(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    if arguments.as_object().is_none_or(|a| !a.is_empty()) { return Err(invalid("tool takes no arguments")); }
    Ok(context.spec.with_index(context.active, |active| active.write_scorecard(&mut context.out)))
}

pub(super) fn query_touches(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let t: Touches = parse(arguments)?;
    for value in &t.landmarks { selector(value)?; }
    let request = QueryRequest::Touches { landmarks: t.landmarks, hops: t.hops, format: t.format.into() };
    Ok(run_index_query(context, IndexOptions::try_from(request).map_err(invalid)?))
}

pub(super) fn query_index(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let request: Query = parse(arguments)?;
    if !QUERY_OPTIONS.contains(&request.option.as_str()) {
        return Err(invalid("query option is not allowlisted"));
    }
    if request.format == Format::Json && !IndexOptions::supports_json(&request.option, request.selector_breakdown) {
        return Err(invalid("query option does not support JSON"));
    }
    let limit = query_witness_limit(request.witness_limit, request.all_witnesses)?;
    let filtered = request.include_local || request.open_only || request.include_possible || request.selector_breakdown
        || request.reads_only || request.writes_only || request.max_depth.is_some() || request.offset.is_some();
    Ok(if !filtered {
        run_query(context, &request.option, request.arg.as_deref(), request.format, limit, request.by_loss)
    } else {
        let options = IndexOptions::try_from(QueryRequest::Filtered {
            option: request.option, arg: request.arg, include_local: request.include_local,
            open_only: request.open_only, include_possible: request.include_possible,
            selector_breakdown: request.selector_breakdown, reads_only: request.reads_only,
            writes_only: request.writes_only, max_depth: request.max_depth, offset: request.offset,
            witness_limit: limit, by_loss: request.by_loss, format: request.format.into(),
        }).map_err(invalid)?;
        run_index_query(context, options)
    })
}
