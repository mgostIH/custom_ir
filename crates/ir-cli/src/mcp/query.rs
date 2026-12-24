//! Bound index queries and their transport argument validation.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use ir_index::{QueryPresentation, QueryRequest, ValidatedQuery};
use super::{FunctionTarget, InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_number, present_string, selector};

pub(super) use ir_index::{FILTERED_QUERY_OPTIONS as QUERY_OPTIONS, MAX_QUERY_HOPS as MAX_HOPS, MAX_TOUCH_LANDMARKS as MAX_LANDMARKS};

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
    #[serde(default)]
    verbose: bool,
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
    #[serde(default)]
    exact_only: bool,
    #[serde(default)]
    preview: bool,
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
    #[serde(default, deserialize_with = "present_string")]
    slot: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    vptr: Option<String>,
    #[serde(default, deserialize_with = "present_number")]
    width: Option<u16>,
    #[serde(default, deserialize_with = "present_string")]
    evidence: Option<String>,
    #[serde(default, deserialize_with = "present_number")]
    limit: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    result_offset: Option<usize>,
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
    #[serde(alias = "target")]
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
    #[serde(alias = "target")]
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
    #[serde(alias = "target")]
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

fn run_validated_query(context: &mut ToolContext<'_, '_, '_>, query: ValidatedQuery, format: Format) -> ToolResult {
    if format == Format::Json && !query.supports_json() {
        return Err(invalid(format!("{} does not support JSON with the supplied query options", query.request().flag())));
    }
    let ToolContext { active, bound, out, overlay, trace, project, spec, .. } = context;
    // Never mix startup image bytes into Archive::Independent or differently placed Archive::PieRuntime.
    let bound = (*bound).filter(|_| active.as_ref().is_some_and(super::Active::is_bound));
    let preview = |at, len| bound.and_then(|b| b.image.exact_preview(at, len));
    let is_xrefs = query.request().flag() == "--xrefs";
    Ok(spec.with_index(active, |active| {
        let hardware = crate::inspect::indexed_hardware(&active.header().semantic_contract.isa);
        let image = bound.map(|_| &preview as &ir_index::display::ImageReader<'_>);
        if is_xrefs && let Some(b) = bound {
            let mut buf = Vec::new();
            active.execute_bound(&query, QueryPresentation {
                hardware, json: format == Format::Json, overlay: overlay.value.as_ref(),
                trace: trace.map(|t| t.trace), image, project: *project, ..Default::default()
            }, &mut buf)?;
            let QueryRequest::Xrefs { selector: target_sel, witness_limit, .. } = query.request() else {
                unreachable!("is_xrefs verified");
            };
            let (target_addr, target_pc) = active.with_bound_session(|session| {
                session.resolve_xref_target(target_sel, overlay.value.as_ref(), *project, hardware)
            })??;
            let join = active.with_bound_session(|session| session.literal_join_index())??;
            let cap = witness_limit.unwrap_or(5);
            return crate::search_image::append_xref_pointers(b.image, Some(&join), target_addr, target_pc, buf, format == Format::Json, cap, out);
        }
        if let Some(b) = bound && query.request().flag() == "--indirect-tables" {
            return crate::search_image::with_image_word_probe(b.image, |probe| {
                active.execute_bound(&query, QueryPresentation {
                    hardware, json: format == Format::Json, overlay: overlay.value.as_ref(),
                    trace: trace.map(|t| t.trace), image, slot_probe: Some(probe), project: *project, ..Default::default()
                }, out)
            });
        }
        active.execute_bound(&query, QueryPresentation {
            hardware, json: format == Format::Json, overlay: overlay.value.as_ref(),
            trace: trace.map(|t| t.trace), image, project: *project, ..Default::default()
        }, out)
    }))
}

fn validate(request: QueryRequest) -> Result<ValidatedQuery, InvalidParams> {
    request.validate().map_err(invalid)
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
    run_validated_query(context, validate(QueryRequest::Stats { top_globals })?, format)
}

pub(super) fn query_field_deps(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let f: FieldDeps = parse(arguments)?;
    selector(&f.selector)?;
    let query = validate(QueryRequest::FieldDeps {
        selector: f.selector, offset: f.offset, direction: f.direction, effect: f.effect, hops: f.hops,
    })?;
    run_validated_query(context, query, f.format)
}

pub(super) fn query_field_accesses(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let f: Fields = parse(arguments)?;
    selector(&f.selector)?;
    let query = validate(QueryRequest::FieldAccesses {
        selector: f.selector, offset: f.offset, reads_only: f.reads_only, writes_only: f.writes_only,
    })?;
    run_validated_query(context, query, f.format)
}

pub(super) fn query_layout(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let l: Layout = parse(arguments)?;
    selector(&l.selector)?;
    run_validated_query(context, validate(QueryRequest::Layout { selector: l.selector })?, l.format)
}

pub(super) fn find_symbols(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Find { pattern, json } = parse(arguments)?;
    let format = if json { Format::Json } else { Format::Text };
    run_validated_query(context, validate(QueryRequest::Find { pattern })?, format)
}

pub(super) fn query_function(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Function { selector, format, verbose } = parse(arguments)?;
    if verbose && format == Format::Json {
        return Err(invalid("verbose applies only to text output"));
    }
    run_validated_query(context, validate(QueryRequest::Function { selector: function_target(selector)?, verbose })?, format)
}

pub(super) fn query_call_sites(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let FunctionTarget { target } = parse(arguments)?;
    run_validated_query(context, validate(QueryRequest::CallSites { selector: function_target(target)? })?, Format::Json)
}

pub(super) fn open_breakdown(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let OpenBreakdown { format, witness_limit, all_witnesses, by_loss } = parse(arguments)?;
    let witness_limit = query_witness_limit(witness_limit, all_witnesses)?;
    run_validated_query(context, validate(QueryRequest::OpenBreakdown { by_loss, witness_limit })?, format)
}

pub(super) fn index_scorecard(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    if arguments.as_object().is_none_or(|a| !a.is_empty()) { return Err(invalid("tool takes no arguments")); }
    Ok(context.spec.with_index(context.active, |active| active.write_scorecard(&mut context.out)))
}

pub(super) fn query_touches(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let t: Touches = parse(arguments)?;
    for value in &t.landmarks { selector(value)?; }
    run_validated_query(context, validate(QueryRequest::Touches { landmarks: t.landmarks, hops: t.hops })?, t.format)
}

pub(super) fn query_index(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let request: Query = parse(arguments)?;
    let limit = query_witness_limit(request.witness_limit, request.all_witnesses)?;
    let query = QueryRequest::from_allowlisted_with_filters(
        &request.option, request.arg, request.include_local, request.open_only, request.exact_only,
        request.include_possible, request.selector_breakdown, request.reads_only, request.writes_only,
        request.max_depth, request.offset, request.slot, request.vptr, request.width, request.evidence,
        request.limit, request.result_offset, limit, request.by_loss,
    ).and_then(|q| q.with_preview(request.preview)).and_then(QueryRequest::validate).map_err(invalid)?;
    run_validated_query(context, query, request.format)
}
