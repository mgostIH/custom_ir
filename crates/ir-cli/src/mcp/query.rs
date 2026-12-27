//! Bound index queries and their transport argument validation.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use ir_index::{QueryPresentation, QueryRequest, ValidatedQuery};
use super::{InvalidParams, ToolContext, ToolResult, invalid, parse, present_number, present_string, selector};

pub(super) use ir_index::{FILTERED_QUERY_OPTIONS as QUERY_OPTIONS, MAX_QUERY_HOPS as MAX_HOPS, MAX_TOUCH_LANDMARKS as MAX_LANDMARKS};

const EXTRA_QUERY_OPTIONS: &[&str] = &[
    "function", "call_sites", "stats", "scorecard", "open_breakdown",
    "field_deps", "field_accesses", "layout", "touches",
];

pub(super) fn all_query_options() -> Vec<&'static str> {
    QUERY_OPTIONS.iter().chain(EXTRA_QUERY_OPTIONS).copied().collect()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Find { pattern: String, #[serde(default)] json: bool }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnifiedQuery {
    option: String,
    #[serde(default, alias = "target", deserialize_with = "present_string")]
    selector: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    arg: Option<String>,
    #[serde(default)]
    landmarks: Option<Vec<String>>,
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
    #[serde(default, deserialize_with = "present_number")]
    witness_limit: Option<usize>,
    #[serde(default)]
    all_witnesses: Option<bool>,
    #[serde(default)]
    by_loss: Option<bool>,
    #[serde(default)]
    include_local: Option<bool>,
    #[serde(default)]
    open_only: Option<bool>,
    #[serde(default)]
    exact_only: Option<bool>,
    #[serde(default)]
    preview: Option<bool>,
    #[serde(default, deserialize_with = "present_number")]
    max_depth: Option<usize>,
    #[serde(default)]
    include_possible: Option<bool>,
    #[serde(default)]
    selector_breakdown: Option<bool>,
    #[serde(default)]
    reads_only: Option<bool>,
    #[serde(default)]
    writes_only: Option<bool>,
    #[serde(default, deserialize_with = "present_string")]
    direction: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    effect: Option<String>,
    #[serde(default, deserialize_with = "present_number")]
    hops: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    top_globals: Option<usize>,
    #[serde(default)]
    verbose: Option<bool>,
    #[serde(default)]
    format: Option<Format>,
}

fn query_witness_limit(limit: Option<usize>, all: bool) -> Result<Option<usize>, InvalidParams> {
    if all && limit.is_some() { return Err(invalid("witness_limit and all_witnesses are mutually exclusive")); }
    Ok(if all { Some(usize::MAX) } else { limit })
}

fn reject_if(condition: bool, field: &str, option: &str) -> Result<(), InvalidParams> {
    if condition {
        return Err(invalid(format!("{field} is not valid with option {option:?}")));
    }
    Ok(())
}

fn run_validated_query(context: &mut ToolContext<'_, '_, '_>, query: ValidatedQuery, format: Format) -> ToolResult {
    if format == Format::Json && !query.supports_json() {
        return Err(invalid(format!("{} does not support JSON with the supplied query options", query.request().flag())));
    }
    let ToolContext { active, bound, out, overlay, trace, project, spec, .. } = context;
    // Never mix startup image bytes into Archive::Independent.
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

pub(super) fn find_symbols(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let Find { pattern, json } = parse(arguments)?;
    let format = if json { Format::Json } else { Format::Text };
    run_validated_query(context, validate(QueryRequest::Find { pattern })?, format)
}

pub(super) fn query_index(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    if arguments.as_object().is_some_and(|o| o.values().any(Value::is_null)) {
        return Err(invalid("query_index arguments do not accept null"));
    }
    let r: UnifiedQuery = parse(arguments)?;
    let opt = r.option.as_str();
    let has_filter_flags = r.arg.is_some() || r.slot.is_some() || r.vptr.is_some() || r.width.is_some()
        || r.evidence.is_some() || r.limit.is_some() || r.result_offset.is_some() || r.include_local.is_some()
        || r.open_only.is_some() || r.exact_only.is_some() || r.preview.is_some() || r.max_depth.is_some()
        || r.include_possible.is_some() || r.selector_breakdown.is_some();
    let has_witness = r.witness_limit.is_some() || r.all_witnesses.is_some() || r.by_loss.is_some();
    let has_rw = r.reads_only.is_some() || r.writes_only.is_some();
    let has_dep = r.direction.is_some() || r.effect.is_some();

    match opt {
        "function" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.landmarks.is_some()
                || r.offset.is_some() || r.hops.is_some() || r.top_globals.is_some(), "extra option", opt)?;
            let sel = r.selector.ok_or_else(|| invalid("function requires selector or target"))?;
            selector(&sel)?;
            let format = r.format.unwrap_or(Format::Text);
            let verbose = r.verbose.unwrap_or(false);
            if verbose && format == Format::Json {
                return Err(invalid("verbose applies only to text output"));
            }
            run_validated_query(context, validate(QueryRequest::Function { selector: sel, verbose })?, format)
        }
        "call_sites" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.landmarks.is_some()
                || r.offset.is_some() || r.hops.is_some() || r.top_globals.is_some() || r.verbose.is_some(),
                "extra option", opt)?;
            if r.format == Some(Format::Text) {
                return Err(invalid("call_sites emits JSON only"));
            }
            let sel = r.selector.ok_or_else(|| invalid("call_sites requires selector or target"))?;
            selector(&sel)?;
            run_validated_query(context, validate(QueryRequest::CallSites { selector: sel })?, Format::Json)
        }
        "stats" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.selector.is_some()
                || r.landmarks.is_some() || r.offset.is_some() || r.hops.is_some() || r.verbose.is_some(),
                "extra option", opt)?;
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::Stats { top_globals: r.top_globals })?, format)
        }
        "scorecard" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.selector.is_some()
                || r.landmarks.is_some() || r.offset.is_some() || r.hops.is_some()
                || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            if r.format == Some(Format::Text) {
                return Err(invalid("scorecard emits JSON only"));
            }
            Ok(context.spec.with_index(context.active, |active| active.write_scorecard(&mut context.out)))
        }
        "open_breakdown" => {
            reject_if(has_filter_flags || has_rw || has_dep || r.selector.is_some()
                || r.landmarks.is_some() || r.offset.is_some() || r.hops.is_some()
                || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            let witness_limit = query_witness_limit(r.witness_limit, r.all_witnesses.unwrap_or(false))?;
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::OpenBreakdown {
                by_loss: r.by_loss.unwrap_or(false), witness_limit,
            })?, format)
        }
        "field_deps" => {
            reject_if(has_filter_flags || has_witness || has_rw || r.landmarks.is_some()
                || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            let sel = r.selector.ok_or_else(|| invalid("field_deps requires selector or target"))?;
            selector(&sel)?;
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::FieldDeps {
                selector: sel, offset: r.offset, direction: r.direction, effect: r.effect, hops: r.hops,
            })?, format)
        }
        "field_accesses" => {
            reject_if(has_filter_flags || has_witness || has_dep || r.landmarks.is_some()
                || r.hops.is_some() || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            let sel = r.selector.ok_or_else(|| invalid("field_accesses requires selector or target"))?;
            selector(&sel)?;
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::FieldAccesses {
                selector: sel, offset: r.offset,
                reads_only: r.reads_only.unwrap_or(false),
                writes_only: r.writes_only.unwrap_or(false),
            })?, format)
        }
        "layout" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.landmarks.is_some()
                || r.offset.is_some() || r.hops.is_some() || r.top_globals.is_some() || r.verbose.is_some(),
                "extra option", opt)?;
            let sel = r.selector.ok_or_else(|| invalid("layout requires selector or target"))?;
            selector(&sel)?;
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::Layout { selector: sel })?, format)
        }
        "touches" => {
            reject_if(has_filter_flags || has_witness || has_rw || has_dep || r.selector.is_some()
                || r.offset.is_some() || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            let landmarks = r.landmarks.ok_or_else(|| invalid("touches requires landmarks"))?;
            for value in &landmarks { selector(value)?; }
            let format = r.format.unwrap_or(Format::Text);
            run_validated_query(context, validate(QueryRequest::Touches { landmarks, hops: r.hops })?, format)
        }
        _ => {
            reject_if(r.selector.is_some() || r.landmarks.is_some() || has_dep || r.hops.is_some()
                || r.top_globals.is_some() || r.verbose.is_some(), "extra option", opt)?;
            let limit = query_witness_limit(r.witness_limit, r.all_witnesses.unwrap_or(false))?;
            let query = QueryRequest::from_allowlisted_with_filters(
                opt, r.arg,
                r.include_local.unwrap_or(false),
                r.open_only.unwrap_or(false),
                r.exact_only.unwrap_or(false),
                r.include_possible.unwrap_or(false),
                r.selector_breakdown.unwrap_or(false),
                r.reads_only.unwrap_or(false),
                r.writes_only.unwrap_or(false),
                r.max_depth, r.offset, r.slot, r.vptr, r.width, r.evidence,
                r.limit, r.result_offset, limit, r.by_loss.unwrap_or(false),
            ).and_then(|q| q.with_preview(r.preview.unwrap_or(false)))
                .and_then(QueryRequest::validate).map_err(invalid)?;
            run_validated_query(context, query, r.format.unwrap_or(Format::Text))
        }
    }
}
