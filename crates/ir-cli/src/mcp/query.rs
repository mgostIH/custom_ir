//! Bound index queries and their transport argument validation.
use serde::Deserialize;
use serde_json::Value;
use crate::format::TextFormat as Format;
use ir_index::QueryPresentation;
use super::{FunctionTarget, InvalidParams, ToolContext, ToolResult, function_target, invalid, parse, present_number, present_string, selector, with_active};

pub(super) const QUERY_OPTIONS: &[&str] = &[
    "--callers", "--callees", "--indirect-sites", "--indirect-tables", "--who-touches",
    "--global-struct", "--top-globals", "--address", "--symbol", "--call-paths",
    "--unknown-causes", "--explain-unknown", "--transitive-effects", "--failures",
    "--xrefs", "--refs-from", "--call-sites", "--list-functions", "--open-breakdown",
];
pub(super) const MAX_LANDMARKS: usize = 16;
pub(super) const MAX_HOPS: usize = 16;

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

fn object_query(name: &str, arguments: Value) -> Result<ir_index::driver::IndexOptions, InvalidParams> {
    // Construct only the supported flag/value pairs, never accept a flag
    // vector or project/image path from a request.
    let mut flags = Vec::new();
    let format = match name {
        "index_stats" => {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Stats {
                #[serde(default)]
                format: Format,
                #[serde(default, deserialize_with = "present_number")]
                top_globals: Option<usize>,
            }
            let request: Stats = parse(arguments)?;
            flags.push("--stats".into());
            if let Some(n) = request.top_globals { flags.extend(["--top-globals".into(), n.to_string()]); }
            request.format
        }
        "query_field_deps" => {
            let f: FieldDeps = parse(arguments)?;
            selector(&f.selector)?;
            flags.extend(["--field-deps".into(), f.selector]);
            for (key,value) in [("--offset",f.offset),("--direction",f.direction),("--effect",f.effect)] {
                if let Some(value) = value { flags.extend([key.into(),value]); }
            }
            if let Some(hops) = f.hops { flags.extend(["--hops".into(),hops.to_string()]); }
            f.format
        }
        "query_field_accesses" => {
            let f: Fields = parse(arguments)?;
            selector(&f.selector)?;
            flags.extend(["--field-accesses".into(), f.selector]);
            if let Some(offset) = f.offset { flags.extend(["--offset".into(), offset]); }
            if f.writes_only { flags.push("--writes-only".into()); }
            if f.reads_only { flags.push("--reads-only".into()); }
            f.format
        }
        "query_layout" => {
            let l: Layout = parse(arguments)?;
            selector(&l.selector)?;
            flags.extend(["--layout".into(), l.selector]);
            l.format
        }
        _ => {
            let t: Touches = parse(arguments)?;
            if !(1..=MAX_LANDMARKS).contains(&t.landmarks.len()) || t.hops.is_some_and(|h| h > MAX_HOPS) {
                return Err(invalid(format!("expected 1..={MAX_LANDMARKS} landmarks and at most {MAX_HOPS} hops")));
            }
            for value in t.landmarks {
                selector(&value)?;
                flags.extend(["--touches".into(), value]);
            }
            if let Some(hops) = t.hops { flags.extend(["--hops".into(), hops.to_string()]); }
            t.format
        }
    };
    if format == Format::Json { flags.extend(["--format".into(), "json".into()]); }
    ir_index::driver::IndexOptions::peel_query("bound", flags).map_err(invalid)
}

fn query_witness_limit(limit: Option<usize>, all: bool) -> Result<Option<usize>, InvalidParams> {
    if all && limit.is_some() { return Err(invalid("witness_limit and all_witnesses are mutually exclusive")); }
    Ok(if all { Some(usize::MAX) } else { limit })
}


pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let ToolContext { active, out, overlay, trace, project, .. } = context;
    let mut query = |option: &str, arg: Option<&str>, format: Format, witness_limit, by_loss| {
        with_active(active, |active| active.session.query_with_presentation(option, arg, &mut *out, QueryPresentation {
            hardware: crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa),
            json: format == Format::Json, overlay: overlay.value.as_ref(), trace: trace.map(|t| t.trace), witness_limit, by_loss,
            project: project.map(|(loaded, _)| *loaded),
        }))
    };
    Ok(match name {
        "index_scorecard" if arguments.as_object().is_none_or(|a| !a.is_empty()) =>
            return Err(invalid("tool takes no arguments")),
        "find_symbols" => {
            let Find { pattern, json } = parse(arguments)?;
            query("--find", Some(&pattern), if json { Format::Json } else { Format::Text }, None, false)
        }
        "query_function" => {
            let Function { selector, format } = parse(arguments)?;
            query("--function", Some(&function_target(selector)?), format, None, false)
        }
        "query_call_sites" => {
            let FunctionTarget { target } = parse(arguments)?;
            query("--call-sites", Some(&function_target(target)?), Format::Json, None, false)
        }
        "index_stats" | "query_field_accesses" | "query_field_deps" | "query_layout" | "query_touches" => {
            let options = object_query(name, arguments)?;
            with_active(active, |active| {
                let hardware = crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa);
                options.run_bound_query(&mut active.session, out, hardware, None,
                    overlay.value.as_ref(), trace.map(|t| t.trace), project.map(|(loaded, _)| *loaded))
            })
        }
        "open_breakdown" => {
            let OpenBreakdown { format, witness_limit, all_witnesses, by_loss } = parse(arguments)?;
            query("--open-breakdown", None, format, query_witness_limit(witness_limit, all_witnesses)?, by_loss)
        }
        "query_index" => {
            let request: Query = parse(arguments)?;
            if !QUERY_OPTIONS.contains(&request.option.as_str()) {
                return Err(invalid("query option is not allowlisted"));
            }
            if request.format == Format::Json && !ir_index::driver::IndexOptions::supports_json(&request.option, request.selector_breakdown) {
                return Err(invalid("query option does not support JSON"));
            }
            let limit = query_witness_limit(request.witness_limit, request.all_witnesses)?;
            let mut filters = Vec::new();
            for (enabled, flag) in [(request.include_local, "--include-local"), (request.open_only, "--open-only"),
                (request.include_possible, "--include-possible"), (request.selector_breakdown, "--selector-breakdown"),
                (request.reads_only, "--reads-only"), (request.writes_only, "--writes-only")]
            {
                if enabled { filters.push(flag.to_owned()); }
            }
            if let Some(depth) = request.max_depth { filters.extend(["--max-depth".into(), depth.to_string()]); }
            if let Some(offset) = request.offset { filters.extend(["--offset".into(), offset]); }
            if filters.is_empty() {
                query(&request.option, request.arg.as_deref(), request.format, limit, request.by_loss)
            } else {
                // Use the CLI's filter validation; the argument remains a single
                // opaque selector, even for call paths and optional arguments.
                if request.by_loss { filters.push("--by-loss".into()); }
                if let Some(n) = limit { filters.extend(["--witness-limit".into(), n.to_string()]); }
                if request.format == Format::Json { filters.extend(["--format".into(), "json".into()]); }
                let options = ir_index::driver::IndexOptions::filtered_query(request.option, request.arg, filters).map_err(invalid)?;
                with_active(active, |active| {
                    let hardware = crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa);
                    options.run_bound_query(&mut active.session, out, hardware, None,
                        overlay.value.as_ref(), trace.map(|t| t.trace), project.map(|(loaded, _)| *loaded))
                })
            }
        }
        "index_scorecard" => with_active(active, |active| active.write_scorecard(out)),
        _ => unreachable!("statically dispatched tool"),
    })
}
