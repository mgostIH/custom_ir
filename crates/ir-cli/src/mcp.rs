//! Newline-delimited MCP stdio transport over startup-bound resources.
use std::{collections::BTreeMap, fs, io::{self, BufRead, Write}};
use std::path::Path;

use ir_analysis::project::{Project, ProvedBodies};
use ir_index::{Header, QueryPresentation, WorkspaceSession, display::contracts_sha256};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::check::{BoundImage, BoundOptions};
use crate::eval;
use crate::format::{Format as InspectFormat, IrFormat, TextFormat as Format};
use crate::image_bytes::{self, Image, Options as ImageOptions, SELECTOR_BYTES};
use crate::inspect::{bound as inspection, options::{Options as InspectOptions, View}, slice_view};
use crate::{audit, challenge, guest, learn, opt, standalone, why};

mod overlay;

pub(super) const USAGE: &str = "\
Usage: custom-ir mcp [--index PATH [--cache PATH]] [((--pe|--elf|--n64) PATH | --real [PATH])] [--max-output-bytes N]
                     [--project PATH] [--overlay PATH [--writable-overlay]] [--trace FILE [--trace-base HEX] [--snapshot FILE]]

--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).
Serve one read-only index bound by --index. An explicit QIDX cache must match that index.
read_image_bytes reads only the guest image loaded at startup, if supplied.
eval_function, eval_call_sites, decompile_pseudo, export_ir, slice_function,
specialize_function, learn_machine, check_*, challenge_observation and explain_why use only startup-bound resources.
The check tools also accept verified inline L1 IR in place of a function selector.
Call-site evaluation requires a matching startup index.
audit reads the bound index; dead branch proofs also require a matching startup image.
scaffold_machine suggests editable contracts from the bound index alone.
opt_ir, eval_ir and compare_functions accept verified inline L1 IR (up to 256 KiB each) without an image
or filesystem access. learn_machine accepts a bounded inline JSON contract;
file-backed bodies are forbidden. These analysis tools accept no filesystem paths.
--project binds the inspection project and exact check receipts to the startup image.
MCP startup does not admit executable summary projects on ELF, PE or N64, or
N64 projects that declare immutable-boot-ranges.
Overlay tools write only with --overlay PATH and --writable-overlay at startup.
Trace and snapshot files are bound only at startup. trace_diff accepts inline JSON/NDJSON, never paths.
Stdio uses one JSON-RPC object per line, not Content-Length framing. Encode
newlines inside strings as JSON escapes. Blank lines are ignored; lines over
1 MiB are rejected and drained before the next request, excluding up to 2 MiB
of inline hexadecimal memory data for eval_function.
--max-output-bytes caps unescaped tool output (default 65536, max 4194304).
CLI parity applies to untruncated output. all_witnesses does not bypass this cap.
Metadata and the JSON-RPC envelope are not included in this cap. Tool text is
JSON with metadata, output, truncated, and original_bytes fields. Per-call
index metadata is compact; initialize (_meta[\"custom-ir/index\"]) and
index_stats include full contracts, as does include_contracts: true on an
index-backed tool. Inline IR calls never include index metadata.";

const MAX_LINE: usize = 1 << 20;
const MAX_EVAL_LINE: usize = MAX_LINE + 2 * eval::MAX_MEMORY_BYTES;
const MAX_OUTPUT: usize = 4 << 20;
const DEFAULT_OUTPUT: usize = 64 << 10;
const PROTOCOL_VERSION: &str = "2025-11-25";
const QUERY_OPTIONS: &[&str] = &[
    "--callers", "--callees", "--indirect-sites", "--indirect-tables", "--who-touches",
    "--global-struct", "--top-globals", "--address", "--symbol", "--call-paths",
    "--unknown-causes", "--explain-unknown", "--transitive-effects", "--failures",
    "--xrefs", "--refs-from", "--call-sites", "--list-functions", "--open-breakdown",
];

pub(super) fn run(args: Vec<String>, mut input: impl BufRead, mut out: impl Write) -> Result<(), String> {
    let (mut index, mut cache, mut cap) = (None, None, None);
    let mut project = None;
    let mut overlay_path = None;
    let mut trace_path = None;
    let mut snapshot = None;
    let mut trace_base = None;
    let mut writable_overlay = false;
    let mut image = ImageOptions::default();
    let mut auto = false;
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if flag == "--base" && args.next_if(|s| s == "auto").is_some() {
            if std::mem::replace(&mut auto,true) { return Err("repeated --base".into()); }
            continue;
        }
        if image.take(&flag, &mut args)? { continue; }
        if flag == "--writable-overlay" {
            if std::mem::replace(&mut writable_overlay, true) { return Err("repeated --writable-overlay".into()); }
            continue;
        }
        let slot = match flag.as_str() {
            "--index" => &mut index,
            "--cache" => &mut cache,
            "--trace" => &mut trace_path,
            "--snapshot" => &mut snapshot,
            "--trace-base" => &mut trace_base,
            "--overlay" => &mut overlay_path,
            "--project" => &mut project,
            "--max-output-bytes" => &mut cap,
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        };
        if slot.is_some() {
            return Err(format!("repeated {flag}"));
        }
        *slot = Some(args.next().filter(|s| !s.is_empty() && !s.starts_with("--"))
            .ok_or_else(|| format!("{flag} requires a value"))?);
    }
    if index.is_none() && cache.is_some() {
        return Err("--cache requires --index".into());
    }
    let cap = cap.as_deref().map_or(Ok(DEFAULT_OUTPUT), str::parse::<usize>)
        .map_err(|_| "--max-output-bytes expects a nonnegative byte count")?.min(MAX_OUTPUT);
    let trace_base = crate::trace_audit::trace_base(trace_base.as_deref(), trace_path.is_some())?;
    if trace_base.is_some() && (image.is_set() || index.is_none()) {
        return Err("--trace-base requires index-only startup with --trace".into());
    }
    if auto && (!image.executable() || image.base().is_some() || trace_path.is_none()) {
        return Err("--base auto requires a relocatable image and --trace, without another --base".into());
    }
    let mut active = index.as_deref().map(|path| Active::open(path, cache.as_deref())).transpose()?;
    let header = active.as_ref().map(|a| a.session.header());
    let mut capture = None;
    // As in eval --snapshot, place an unbased PIE before interpreting
    // runtime register or memory words. Never reopen the trace per request.
    let (image, source) = if let Some(path) = trace_path.as_deref().filter(|_| image.executable() && image.base().is_none()) {
        image.load_with_data(auto, Some(&mut |digest| {
            let trace = match header.and_then(crate::trace_audit::index_base) {
                Some(base) if !auto => ir_index::trace::Trace::load(Path::new(path), digest, base)?,
                _ => ir_index::trace::Trace::load_runtime(Path::new(path), digest)?,
            };
            let base = trace.image_base;
            capture = Some(trace.bind_isa("x86")?);
            Ok(base)
        }), project.is_some())?
    } else { image.load_for_project(project.is_some())? };
    let mut trace = if let Some(trace) = capture {
        let image = image.as_ref().ok_or("missing executable")?;
        if let Some(header) = header { image.check_index(header)?; }
        if trace.image_base != image.load_base() { return Err("trace base does not match fixed image".into()); }
        Some(trace)
    } else {
        trace_path.as_deref().map(|path| match (image.as_ref(), header) {
            (None, Some(header)) => crate::trace_audit::load_at(path, header, trace_base),
            _ => crate::trace_audit::load_bound(path, image.as_ref(), header),
        }).transpose()?
    };
    if let Some(path) = snapshot {
        trace.as_mut().ok_or("--snapshot requires --trace")?.attach_snapshots(Path::new(&path))?;
    }
    let project = project.as_deref().map(Path::new);
    let index_project = if image.is_none() && let Some(path) = project {
        let contract = &header.ok_or("--project requires a startup image or index")?.semantic_contract;
        let loaded = Project::load(path)?;
        loaded.check_image(&contract.sha1, &contract.isa, &contract.abi)?;
        loaded.check_placement(contract.placement.load_base())?;
        Some(loaded)
    } else { None };
    let mut serve = |bound: Option<&BoundImage<'_, '_>>| {
        if let Some(bound) = bound
            && let Some(project) = bound.project_data
        {
            if !matches!(bound.image, Image::Real { .. }) && !project.summaries.is_empty() {
                return Err("MCP startup --project does not support ELF, PE or N64 projects with summary receipts".into());
            }
            if matches!(bound.image, Image::N64 { .. }) && project.manifest.contracts.iter().any(|c| c == "immutable-boot-ranges") {
                return Err("MCP startup --project does not support the N64 immutable-boot-ranges contract".into());
            }
        }
        let project_data = bound.and_then(|bound| bound.project_data.map(|loaded| {
            let proved = if let (Image::Real { bytes, .. }, Some(cartridge)) = (bound.image, bound.cartridge) {
                // Check-only preconditions are valid for scoped checks, not body replacement.
                let inspection = if loaded.summaries.iter().any(check_only_receipt) {
                    let mut eligible = loaded.clone();
                    eligible.summaries.retain(|receipt| !check_only_receipt(receipt));
                    std::borrow::Cow::Owned(eligible)
                } else { std::borrow::Cow::Borrowed(loaded) };
                if inspection.summaries.is_empty() { Ok(ProvedBodies::default()) }
                else { crate::inspect::prove_cartridge_bodies(&inspection, bytes, cartridge, &cartridge.function_catalog()) }
            } else { Ok(ProvedBodies::default()) };
            (loaded, proved)
        })).or_else(|| index_project.as_ref().map(|p| (p,Ok(ProvedBodies::default()))));
        let image = bound.map(|bound| bound.image);
        let classes = image.filter(|_| trace.is_some()).map(crate::inspect::executable::bound_trace_classes)
            .transpose()?.unwrap_or_default();
        let trace = trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation { trace, classes: &classes });
        let mut overlay = overlay::State::open(overlay_path.as_ref().map(Into::into), project, writable_overlay, image,
            active.as_ref().map(|active| &active.session))?;
        serve_requests(&mut input, &mut out, &mut active, bound, project_data.as_ref(), &mut overlay, trace, cap)
    };
    match image.as_ref() {
        Some(image) => guest::with_image(image, source, project, |bound| serve(Some(bound))),
        None => serve(None),
    }
}

#[allow(clippy::too_many_arguments)]
fn serve_requests(mut input: impl BufRead, mut out: impl Write, active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project_data: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, cap: usize,
) -> Result<(), String> {
    let mut line = Vec::new();
    loop {
        line.clear();
        // Read at most one byte past the cap; discard the rest without buffering.
        let read = std::io::Read::take(&mut input, (MAX_EVAL_LINE + 1) as u64)
            .read_until(b'\n', &mut line).map_err(|e| e.to_string())?;
        if read == 0 { return Ok(()); }
        let content = line.strip_suffix(b"\n").unwrap_or(&line);
        let response = if content.len() > MAX_EVAL_LINE {
            input.skip_until(b'\n').map_err(|e| e.to_string())?;
            Some(rpc_error(Value::Null, -32700, "Request line exceeds maximum size"))
        } else if content.len() <= MAX_LINE && content.iter().all(u8::is_ascii_whitespace) {
            None
        } else {
            respond(content, active, bound, project_data, overlay, trace, cap)
        };
        if let Some(response) = response {
            serde_json::to_writer(&mut out, &response).map_err(|e| e.to_string())?;
            out.write_all(b"\n").and_then(|()| out.flush()).map_err(|e| e.to_string())?;
        }
    }
}

fn check_only_receipt(receipt: &ir_analysis::project::VerifiedSummary) -> bool {
    receipt.guarded_return.is_none() && !receipt.contract.preconditions.is_empty()
}

struct Active {
    session: WorkspaceSession,
    contracts_sha256: String,
    scorecard: Option<Vec<u8>>,
    callees: Option<ir_report::brief::CalleeIndex>,
}

impl Active {
    fn open(path: &str, cache: Option<&str>) -> Result<Self, String> {
        fn regular(path: &str) -> Result<(), String> {
            if fs::metadata(path).map_err(|e| format!("{path:?}: {e}"))?.is_file() {
                Ok(())
            } else {
                Err(format!("{path:?}: expected a regular file"))
            }
        }
        regular(path)?;
        let session = if let Some(cache) = cache {
            regular(cache)?;
            WorkspaceSession::open_with_cache(path, cache)?
        } else {
            WorkspaceSession::open(path)?
        };
        let contracts_sha256 = contracts_sha256(session.header()).map_err(|error| error.to_string())?;
        Ok(Self { session, scorecard: None, callees: None, contracts_sha256 })
    }

    fn metadata(&self, full: bool) -> IndexMetadata<'_> {
        IndexMetadata::new(self.session.header(), &self.contracts_sha256, full)
    }

    fn write_scorecard(&mut self, out: &mut impl Write) -> Result<(), String> {
        // Retain the encoded summary for repeated requests.
        if self.scorecard.is_none() {
            let mut bytes = Vec::new();
            crate::scorecard::emit(&self.session.scorecard()?, &mut bytes).map_err(|e| e.to_string())?;
            self.scorecard = Some(bytes);
        }
        out.write_all(self.scorecard.as_deref().unwrap_or_default()).map_err(|e| e.to_string())
    }
}

fn rpc_error(id: Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

type InvalidParams = (i32, String);

fn invalid(message: impl Into<String>) -> InvalidParams { (-32602, message.into()) }

// serde_json::Value normally keeps the last occurrence. Check keys while
// streaming every map, before that loss of information. Propagate a flag
// rather than a syntax error so a valid request retains its JSON-RPC id.
struct RequestValue(Value, bool);

impl<'de> serde::Deserialize<'de> for RequestValue {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = RequestValue;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("a JSON value") }
            fn visit_bool<E>(self, v: bool) -> Result<RequestValue, E> { Ok(RequestValue(v.into(), false)) }
            fn visit_i64<E>(self, v: i64) -> Result<RequestValue, E> { Ok(RequestValue(v.into(), false)) }
            fn visit_u64<E>(self, v: u64) -> Result<RequestValue, E> { Ok(RequestValue(v.into(), false)) }
            fn visit_f64<E>(self, v: f64) -> Result<RequestValue, E> { Ok(RequestValue(v.into(), false)) }
            fn visit_str<E>(self, v: &str) -> Result<RequestValue, E> { Ok(RequestValue(v.into(), false)) }
            fn visit_unit<E>(self) -> Result<RequestValue, E> { Ok(RequestValue(Value::Null, false)) }
            fn visit_seq<S: serde::de::SeqAccess<'de>>(self, mut seq: S) -> Result<RequestValue, S::Error> {
                let mut values = Vec::new();
                let mut duplicate = false;
                while let Some(RequestValue(value, nested)) = seq.next_element()? {
                    duplicate |= nested;
                    values.push(value);
                }
                Ok(RequestValue(Value::Array(values), duplicate))
            }
            fn visit_map<M: serde::de::MapAccess<'de>>(self, mut map: M) -> Result<RequestValue, M::Error> {
                let mut fields = serde_json::Map::new();
                let mut duplicate = false;
                while let Some((key, RequestValue(value, nested))) = map.next_entry::<String, RequestValue>()? {
                    duplicate |= nested;
                    match fields.entry(key) {
                        serde_json::map::Entry::Vacant(slot) => { slot.insert(value); }
                        serde_json::map::Entry::Occupied(_) => duplicate = true,
                    }
                }
                Ok(RequestValue(Value::Object(fields), duplicate))
            }
        }
        decoder.deserialize_any(Visitor)
    }
}

fn respond(line: &[u8], active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, cap: usize,
) -> Option<Value> {
    let RequestValue(mut request, duplicate) = match serde_json::from_slice(line) {
        Ok(request) => request,
        Err(_) => return Some(rpc_error(Value::Null, -32700, "Parse error")),
    };
    // Keep the original framing budget for everything except the hex bytes.
    // The evaluator enforces the decoded aggregate cap independently.
    if line.len() > MAX_LINE {
        let params = &request["params"];
        let valid_memory = || params["arguments"]["memory"].as_array().into_iter().flatten()
            .filter_map(|s| eval::inline_memory_size(s.as_str()?).ok())
            .sum::<usize>().min(eval::MAX_MEMORY_BYTES);
        if request["method"] != "tools/call" || params["name"] != "eval_function" || line.len() > MAX_LINE + 2 * valid_memory() {
            return Some(rpc_error(Value::Null, -32700, "Request line exceeds 1 MiB"));
        }
    }
    let bad_request = || Some(rpc_error(Value::Null, -32600, "Invalid request"));
    let Some(fields) = request.as_object_mut() else { return bad_request(); };
    if fields.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return bad_request();
    }
    let Some(Value::String(method)) = fields.remove("method") else { return bad_request(); };
    let id = fields.remove("id")?;
    if !(id.is_string() || id.is_number() || id.is_null()) {
        return bad_request();
    }
    if duplicate { return Some(rpc_error(id, -32602, "duplicate JSON object key")); }
    let params = fields.remove("params").unwrap_or_else(|| json!({}));
    let result = match method.as_str() {
        "initialize" => match params.get("protocolVersion").and_then(Value::as_str) {
            Some(version @ ("2024-11-05" | "2025-06-18" | PROTOCOL_VERSION)) => Ok(initialized(version, active.as_ref())),
            Some(_) => Ok(initialized(PROTOCOL_VERSION, active.as_ref())),
            None => Err(invalid("initialize requires a string protocolVersion")),
        },
        "ping" | "tools/list" if !params.is_object() => Err(invalid("params must be an object")),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(tools(overlay.writable())),
        "tools/call" => call(params, active, bound, project, overlay, trace, cap),
        _ => Err((-32601, "Method not found".into())),
    };
    Some(match result {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err((code, message)) => rpc_error(id, code, &message),
    })
}

fn initialized(version: &str, active: Option<&Active>) -> Value {
    let mut result = json!({ "protocolVersion": version, "capabilities": {"tools": {}},
        "serverInfo": {"name": "custom-ir", "version": env!("CARGO_PKG_VERSION")} });
    if let Some(active) = active {
        result["_meta"] = json!({"custom-ir/index": active.metadata(true)});
    }
    result
}

fn tool(name: &str, description: &str, properties: Value, required: &[&str]) -> Value {
    json!({"name": name, "description": description, "inputSchema": {
        "type": "object", "properties": properties, "required": required, "additionalProperties": false
    }})
}

// Unicode White_Space, matching Rust's trim; ECMAScript \s has a different set.
const NON_BLANK: &str = r"[^\u0009-\u000D\u0020\u0085\u00A0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]";
const MAX_LANDMARKS: usize = 16;
const MAX_HOPS: usize = 16;

fn function_tool(name: &str, description: &str, primary: &str, properties: Value, required: &[&str]) -> Value {
    let alias = if primary == "target" { "selector" } else { "target" };
    let mut definition = tool(name, &format!("{description} Supply either {primary} or {alias}, not both."),
        properties, required);
    let schema = &mut definition["inputSchema"];
    schema["properties"][primary] = json!({"type": "string", "pattern": NON_BLANK,
        "description": format!("Printable function selector, at most {SELECTOR_BYTES} UTF-8 bytes.")});
    schema["properties"][alias] = schema["properties"][primary].clone();
    schema["oneOf"] = json!([{"required": [primary]}, {"required": [alias]}]);
    if name == "explain_why" {
        schema["oneOf"].as_array_mut().expect("selector alternatives").push(json!({"required":["site"],
            "properties":{"kind":{"enum":["indirect_site","indirect-site"]},"site":{"pattern":"^0[xX][0-9a-fA-F]+(?:/ctx[0-9]+)?$"}},
            "not":{"anyOf":[{"required":["target"]},{"required":["selector"]}]}}));
    }
    definition
}

fn inspection_tool(name: &str, description: &str, mut properties: Value, required: &[&str]) -> Value {
    properties["max_functions"] = json!({"type":"integer","minimum":1,
        "maximum":ir_analysis::discover::Limits::default().max_functions});
    properties["root_only"] = json!({"type":"boolean","default":true});
    properties["assume_default_mxcsr"] = json!({"type":"boolean"});
    properties["assume_aligned_loads"] = json!({"type":"boolean",
        "description":"Assume natural load alignment (GBA and N64 only)."});
    if name != "specialize_function" {
        properties["view"] = json!({"type":"string","enum":["canonical","guided","clean"],
            "description":"Defaults to canonical unless mem2reg selects clean."});
        properties["mem2reg"] = json!({"type":"boolean",
            "description":"Promote private stack locals; implies clean and excludes strict."});
    }
    function_tool(name, description, "target", properties, required)
}

fn tools(writable: bool) -> Value {
    let string = json!({"type": "string"});
    let format = json!({"type": "string", "enum": ["text", "json"]});
    let boolean = json!({"type": "boolean"});
    let count = |max| json!({"type": "integer", "minimum": 1, "maximum": max});
    let literal = json!({"anyOf": [string, {"type": "integer", "minimum": 0}]});
    let mut entry = literal.clone();
    entry["description"] = json!("Function symbol name or guest entry address (integer or hexadecimal string).");
    let memory = json!({"type":"array","maxItems":eval::MAX_MEMORY_REGIONS,"uniqueItems":true,
        "items":{"type":"string","pattern":"^(?:0[xX])?[0-9a-fA-F]+=(?:[0-9a-fA-F]{2})+$"},
        "description":"Writable ADDR=HEX regions as in --mem. Hexadecimal guest addresses and nonempty byte pairs only; \
            1 MiB total. No paths, gaps in an address span, overlaps, or shadowing executable code or existing mappings."});
    let regs = json!({"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": literal});
    let buffers = json!({"type": "object", "maxProperties": eval::MAX_BUFFERS, "additionalProperties": {
        "anyOf": [count(eval::MAX_BUFFER), {"type": "string", "maxLength": eval::MAX_BUFFER * 2}]}});
    let inspections = json!({"type": "array", "items": string, "maxItems": eval::MAX_INSPECTIONS});
    let ir_format = json!({"type": "string", "enum": ["ir", "pseudo", "ir-json"]});
    let ir = json!({"type": "string", "minLength": 1, "maxLength": standalone::MAX_INLINE_IR_BYTES,
        "description": "Verified L1 IR text, at most 262144 UTF-8 bytes."});
    let mut comparison_ir = ir.clone();
    comparison_ir["description"] = json!(format!(
        "Verified inline L1 IR, at most {} UTF-8 bytes, {} blocks and {} instructions per function; \
         at most {} bits per value and {} lanes per lane_map result.",
        standalone::MAX_INLINE_IR_BYTES, crate::compare::MAX_INLINE_BLOCKS, crate::compare::MAX_INLINE_INSTS,
        standalone::MAX_INLINE_WIDTH, standalone::MAX_INLINE_LANES));
    let witness_limit = json!({"type": "integer", "minimum": 0, "description": "Cap witnesses; 0 suppresses examples."});
    let all_witnesses = json!({"type": "boolean", "description": "Show all witnesses; incompatible with witness_limit when true."});
    let subject = json!({"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK});
    let mut tools = vec![
        tool("compare_functions", "Compare two inline L1 functions. Independent check query or cumulative return/events/ram observations; no paths.",
            json!({"left_ir":comparison_ir,"right_ir":comparison_ir,"options":{"type":"object","additionalProperties":false,"properties":{
                "format":format,"observe":{"enum":["return","events","ram"]},
                "registers":{"type":"array","items":string,"maxItems":64},
                "zero_extend":{"type":"array","items":string,"maxItems":64,"description":"regN:bits entry zero-extension premises"},
                "private_stack":{"type":"string","description":"regN:frame_bytes:alignment"},
                "left_table":{"type":"string","description":"hex_address:hex_bytes"},
                "right_table":{"type":"string","description":"hex_address:hex_bytes"},
                "assert":string,"bounds":string,"reach":string,"max_blocks":count(256)
            }}}), &["left_ir","right_ir"]),
        tool("index_stats", "Report index statistics and full index metadata.",
            json!({"format":{"type":"string","enum":["text","json"],"default":"text"},
                "top_globals":{"type":"integer","minimum":0,"description":"Include the N highest-ranked global objects."}}), &[]),
        tool("trace_audit", "Compare startup-bound runtime witnesses with the active static index.", json!({"format":format}), &[]),
        tool("trace_diff", "Subtract inline traces (JSON documents or NDJSON strings). Joins the startup index when present. No paths.",
            crate::trace_diff::schema(&format), &["include"]),
        tool("audit", "Caller statistics, dead-branch & div0 SAT proofs, ROM-table target checks, or write blast-radius by layout with per-write coverage. Only completed writes contribute overlaps. Provenance lists all applicable inside/outside-extent facts. Incomplete coverage cannot prove disjointness. No paths.",
            json!({"mode":{"enum":["outlier_callers","arithmetic_anomalies","rom_table_targets","blast_radius"]},"format":format,
                "min_callers":{"type":"integer","minimum":2},"min_majority":{"type":"number","exclusiveMinimum":0.5,"maximum":1},
                "exclude_pointers":{"type":"boolean"},
                "functions":{"type":"array","maxItems":audit::MAX_FUNCTIONS,
                    "items":{"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK}},
                "max_functions":count(audit::MAX_FUNCTIONS),"max_results":count(audit::MAX_RESULTS),
                "per_function_ticks":{"type":"integer","minimum":1,"description":"Clamped to max_ticks; defaults to 250000 on sweeps and the full allowance on targeted audits."},
                "include_trap_guards":boolean,"divisions_only":boolean,
                "max_ticks":{"type":"integer","minimum":1,"maximum":ir_sat::path::Limits::default().max_ticks},
                "max_oob_indices":count(audit::MAX_OOB_INDICES),
                "site":{"type":"string","maxLength":64,"pattern":NON_BLANK,"description":"Hex PC[/ctxN] or CTX:PC; defaults to the function context."},
                "index_range":{"type":"string","maxLength":64,"pattern":NON_BLANK}}), &["mode"]),
        tool("find_symbols", "Search raw and demangled function names and object names.",
            json!({"pattern": string, "json": {"type": "boolean"}}), &["pattern"]),
        function_tool("query_function", "Report a function's recorded signature, effects, accesses, returns and shapes.",
            "selector", json!({"format": format}), &[]),
        tool("query_index", "Run a read-only index query; --call-paths takes FROM and TO separated by a newline. \
            Filter callees with include_local, indirect sites with open_only, and call paths or transitive effects with max_depth. \
            Global queries accept include_possible, selector_breakdown, reads_only or writes_only, and offset.",
            json!({"option": {"type": "string", "enum": QUERY_OPTIONS}, "arg": string, "format": format,
                "include_local":boolean,"open_only":boolean,"max_depth":{"type":"integer","minimum":0},
                "include_possible":boolean,"selector_breakdown":boolean,"reads_only":boolean,"writes_only":boolean,
                "offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
                "by_loss": boolean, "witness_limit": witness_limit, "all_witnesses": all_witnesses}), &["option"]),
        tool("query_field_deps", "Follow observed read-to-write payload dependencies. Offset queries separate possible_unbounded modular matches from exact or bounded starts.",
            json!({"selector":subject,"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
                "direction":{"enum":["backward","forward"]},"effect":{"enum":["decrease","increase","zero","any"]},
                "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":format}), &["selector"]),
        tool("query_field_accesses", "Observed direct sites and constant-routed callers of a global, table or function input.",
            json!({"selector":subject,"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
                "writes_only":boolean,"reads_only":boolean,"format":format}), &["selector"]),
        tool("query_layout", "Static fields and shapes, plus observed-runtime overlays from startup --trace and optional --snapshot.",
            json!({"selector":subject,"format":format}), &["selector"]),
        tool("query_touches", "Intersect direct-call neighborhoods of globals, ranges, entries and fields. Filters by the startup trace when bound.",
            json!({"landmarks":{"type":"array","minItems":1,"maxItems":MAX_LANDMARKS,"items":subject},
                "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":format}), &["landmarks"]),
        tool("open_breakdown", "Partition open indirect sites by evidence or loss. CLI parity applies to untruncated output; all_witnesses still observes the server output cap (default 64 KiB).",
            json!({"format": format, "by_loss": boolean, "witness_limit": witness_limit, "all_witnesses": all_witnesses}), &[]),
        tool("index_scorecard", "Report deterministic index evaluation metrics as JSON.", json!({}), &[]),
        function_tool("query_call_sites", "Report paired arguments at known direct call sites of an indexed target.",
            "target", json!({}), &[]),
        tool("read_image_bytes", "Read initial bytes from the guest image bound at startup; never reads a request-supplied path.",
            json!({"address": {"anyOf": [string, {"type": "integer", "minimum": 0}]},
                "length": {"type": "integer", "minimum": 1, "maximum": image_bytes::MAX_LENGTH}}), &["address", "length"]),
        tool("eval_function", "Evaluate a function in the guest image bound at startup.",
            json!({"entry": entry, "regs": regs, "buffers": buffers, "memory": memory, "alloc": literal, "free": literal,
                "max_steps": count(eval::MAX_STEPS), "assume_default_mxcsr": boolean, "stop_at": literal,
                "inspect_mem": inspections, "smt_concretize": string, "include_initial_data": boolean}), &["entry"]),
        tool("eval_snapshot", "Evaluate a captured invocation by ID from the trace bound at startup. Optional entry must match the captured PC.",
            json!({"snapshot_id": string, "entry":entry, "assume_default_mxcsr":boolean,
                "regs": {"type": "object", "additionalProperties": literal},
                "max_steps": count(eval::MAX_STEPS), "stop_at": literal,
                "inspect_mem": {"type": "array", "items": string, "maxItems": eval::MAX_INSPECTIONS}}), &["snapshot_id"]),
        function_tool("eval_call_sites", "Evaluate paired direct call-site inputs from the active index in its matching startup-bound image.",
            "target", json!({"force": boolean, "max_steps": count(eval::MAX_STEPS),
                "max_total_steps": count(eval::MAX_TOTAL_STEPS), "max_sites": count(eval::MAX_SITES),
                "assume_default_mxcsr": boolean, "include_initial_data": boolean}), &[]),
        inspection_tool("decompile_pseudo", "Render a function from the startup-bound guest image and active index/overlay.",
            json!({"strict": boolean, "verbose": boolean, "smt_prune": boolean}), &[]),
        inspection_tool("export_ir", "Export structured L1 JSON from the startup-bound guest image and optional matching index.",
            json!({}), &[]),
        inspection_tool("slice_function", "Compute a directional slice from the startup-bound guest image.",
            json!({"direction": {"type": "string", "enum": ["backward", "forward"]},
                "seed": {"type": "string", "pattern": NON_BLANK,
                    "description": format!("Printable slice selector, at most {SELECTOR_BYTES} UTF-8 bytes: {}", slice_view::SELECTORS)},
                "format": format, "strict_flat_memory": boolean, "full_memory": boolean}), &["direction", "seed"]),
        inspection_tool("specialize_function", "Specialize one canonical L1 root from the startup-bound image.",
            json!({"regs": {"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": literal},
                "format": ir_format, "include_initial_data": boolean, "verbose": boolean, "strict": boolean,
                "closed_image": boolean, "inline_leaves": boolean, "saturate": boolean, "probe": boolean, "smt_prune": boolean}), &[]),
        tool("opt_ir", "Optimize verified inline L1 IR without an image or disk access.",
            json!({"ir": ir, "specialize": boolean, "simplify": boolean, "cse": boolean, "saturate": boolean, "probe": boolean, "smt_prune": boolean, "validate": boolean,
                "format": ir_format}), &["ir"]),
        tool("eval_ir", "Evaluate inline L1 in scratch memory, or with entry in the startup-bound guest image sandbox.",
            json!({"ir": ir, "abi": abi_schema(), "args": regs, "regs": regs, "buffers": buffers,
                "entry": literal, "inputs": regs, "include_initial_data": boolean, "assume_default_mxcsr": boolean,
                "inspect_mem": inspections, "max_steps": count(eval::MAX_STEPS), "format": format}), &["ir"]),
        scaffold_tool(),
        tool("learn_machine", "Learn a reset machine from the startup-bound image and a bounded inline contract; no bodies or paths.",
            json!({"contract": learn_schema(&literal, &regs), "assume_default_mxcsr": boolean,
                "include_initial_data": boolean, "format": format}), &["contract"]),
        proof_tool("challenge_observation", "Check an observation at an exact instruction phase in the startup image.",
            json!({
                "observation": observation_schema(),
                "require_reachable": boolean, "format": format, "ram": boolean, "private_stack": boolean,
                "assume_aligned_loads": boolean, "assume_default_mxcsr": boolean,
            }), &["observation"]),
        function_tool("explain_why", "Explain a decision in the startup image or an indirect site in the startup index. A unique indirect_site 0xPC needs no selector. For bbN and all other queries:",
            "target", json!({
                "kind": {"type": "string", "enum": ["guarded_return", "guarded-return", "l3_projection", "l3-projection",
                    "smt_proof", "smt-proof", "smt-prune", "indirect_site", "indirect-site"]},
                "site": string, "value": string, "format": format, "ram": boolean, "private_stack": boolean,
                "synthesize": boolean, "verify": boolean,
                "assume_aligned_loads": boolean, "assume_default_mxcsr": boolean,
            }), &["kind"]),
    ];
    for (name, description) in [
        ("check_reach", "Check reachability: query is bbN, return, or 0xPC."),
        ("check_bounds", "Check bounds and known bits: query is BLOCK:OPERAND. return:REG joins every return."),
        ("check_assert", "Prove or refute a bit-vector formula: query is BLOCK:FORMULA."),
        ("check_depends_on", "Check dependence: query is BLOCK:OPERAND:INPUT."),
    ] {
        let mut check = proof_tool(name, &format!("{description} Alternatively pass inline IR instead of a function selector."),
            json!({"ir": ir, "query": string, "block": string,
            "format": format, "require_reachable": boolean,
            "max_steps": count(MAX_CHECK_STEPS),
            "inline_depth": {"type": "integer", "minimum": 0, "maximum": MAX_INLINE_DEPTH},
            "private_stack": boolean, "ram": boolean,
            "assume_aligned_loads": boolean, "assume_default_mxcsr": boolean,
        }), &["query"]);
        check["inputSchema"]["oneOf"].as_array_mut().expect("functional selectors").push(json!({"required":["ir"]}));
        if matches!(name,"check_reach" | "check_bounds") {
            check["inputSchema"]["properties"]["use_caller_ranges"] = json!({"type":"boolean",
                "description":"Condition the result on observed argument ranges from the startup index."});
        }
        if name == "check_reach" {
            check["inputSchema"]["properties"]["emit_seed"] = json!({"type":"boolean",
                "description":"Include a replayed guest witness seed inline (JSON output only)."});
        }
        if name != "check_depends_on" {
            check["inputSchema"]["properties"]["synthesize"] = json!({"type":"boolean",
                "description":"Refine residual loop queries and return tactic outcomes inline; no output path."});
        }
        tools.push(check);
    }
    if writable { tools.extend(overlay::tools()); }
    for tool in &mut tools {
        let name = tool["name"].as_str().expect("tool name");
        if name == "compare_functions" {
            let props = &mut tool["inputSchema"]["properties"];
            let options = props["options"]["properties"].as_object().expect("comparison options").clone();
            props.as_object_mut().expect("properties").extend(options);
        } else if grouped_options(name) {
            let props = &mut tool["inputSchema"]["properties"];
            let mut options = props.as_object().expect("properties").clone();
            options.retain(|key, _| option_field(key));
            props["options"] = json!({"type":"object","additionalProperties":false,"properties":options,
                "description":"Pass options here or at top level; do not repeat a field."});
        }
        if let Some(options) = tool["inputSchema"]["properties"]["options"]["properties"].as_object() {
            let exclusions: Vec<_> = options.keys().filter(|key| tool["inputSchema"]["properties"].get(*key).is_some())
                .map(|key| json!({"not":{"required":["options",key],"properties":{"options":{"required":[key]}}}})).collect();
            if !exclusions.is_empty() { tool["inputSchema"]["allOf"] = Value::Array(exclusions); }
            if matches!(tool["name"].as_str(),Some("check_reach" | "check_bounds")) {
                tool["inputSchema"]["allOf"].as_array_mut().expect("grouped check options").push(json!({
                    "if":{"required":["ir"]},
                    "then":{"properties":{"use_caller_ranges":{"const":false},
                        "options":{"properties":{"use_caller_ranges":{"const":false}}}}}
                }));
            }
        }
        if has_index_metadata(tool["name"].as_str().expect("tool name")) {
            tool["inputSchema"]["properties"]["include_contracts"] = json!({"type": "boolean",
                "description": "Include the full contract prose when index metadata applies."});
        }
    }
    json!({"tools": tools})
}

fn proof_tool(name: &str, description: &str, mut properties: Value, required: &[&str]) -> Value {
    let limits = ir_sat::path::Limits::default();
    let count = |maximum| json!({"type": "integer", "minimum": 1, "maximum": maximum});
    for (field, maximum) in [
        ("max_blocks", limits.max_blocks), ("max_ops", limits.max_ops), ("max_gates", limits.max_gates),
        ("max_calls", limits.max_calls), ("max_table_bytes", limits.max_table_cells),
    ] {
        properties[field] = count(maximum);
    }
    properties["max_ticks"] = json!({"type": "integer", "minimum": 1, "maximum": limits.max_ticks});
    function_tool(name, description, "target", properties, required)
}

fn observation_schema() -> Value {
    let text = |maximum| json!({"type": "string", "minLength": 1, "maxLength": maximum});
    let pc = text(challenge::MAX_PC_BYTES);
    let selected = |kind| json!({"type": "object", "additionalProperties": false,
        "required": ["kind"], "oneOf": [{"required":["pc"]}, {"required":["record"]}],
        "properties": {"kind": {"const": kind}, "pc": pc, "record": {"type": "integer", "minimum": 0}}});
    json!({"oneOf": [
        {"type": "object", "additionalProperties": false, "required": ["kind", "pc", "claim"],
            "properties": {"kind": {"const": "inline"}, "pc": pc, "claim": text(challenge::MAX_CLAIM_BYTES),
                "observed_value": text(challenge::MAX_VALUE_BYTES), "source": text(challenge::MAX_SOURCE_BYTES)}},
        selected("trace"), selected("overlay")
    ]})
}

fn abi_schema() -> Value { json!({"type": "string", "enum": ["sysv", "win64", "o32", "aapcs"]}) }

fn scaffold_tool() -> Value {
    let selector = json!({"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK});
    let mut definition = tool("scaffold_machine",
        "Suggest a JSON machine contract from the active index. Review candidate cells, reset bases, inputs and helper assumptions before use. No paths.",
        json!({"entry":selector,"handlers":{"type":"array","minItems":1,"maxItems":learn::MAX_HANDLERS,"items":selector},
            "format":{"const":"json"}}), &[]);
    definition["inputSchema"]["oneOf"] = json!([{"required":["entry"]},{"required":["handlers"]}]);
    definition
}

fn learn_schema(literal: &Value, regs: &Value) -> Value {
    let object = |properties, required: &[&str]| json!({"type": "object", "additionalProperties": false, "properties": properties, "required": required});
    let list = |items: &Value, max| json!({"type": "array", "maxItems": max, "items": items});
    let width = json!({"type": "integer", "minimum": 1, "maximum": 64});
    let coordinates = json!({
        "address": literal, "register": literal, "reg": literal, "width": width,
        "offset": {"anyOf": [{"type": "string"}, {"type": "integer"}]},
    });
    let mut state = object(coordinates, &["width"]);
    let ram_width = json!({"enum": [8, 16, 32, 64]});
    state["oneOf"] = json!([
        {"required":["address"],"properties":{"register":false,"reg":false,"offset":false,"width":ram_width}},
        {"required":["register"],"properties":{"address":false,"reg":false,"offset":false}},
        {"required":["reg","offset"],"properties":{"address":false,"register":false,"width":ram_width}}
    ]);
    let mut input = state.clone();
    input["required"] = json!(["width","name"]);
    input["properties"]["name"] = json!({"type":"string","minLength":1,"maxLength":learn::MAX_INPUT_NAME_BYTES});
    input["properties"]["values"] = json!({"type":"array","minItems":1,"maxItems":learn::MAX_VALUES,"items":literal});
    input["properties"]["range"] = json!({"type":"array","minItems":2,"maxItems":2,"items":literal});
    input["properties"]["domain"] = json!({"const":"full"});
    input["allOf"] = json!([{"oneOf":[{"required":["values"]},{"required":["range"]},{"required":["domain"]}]}]);
    let mut named = state.clone();
    named["properties"]["name"] = json!({"type":"string","pattern":NON_BLANK,"maxLength":learn::MAX_INPUT_NAME_BYTES});
    named["required"] = json!(["width","name"]);
    let cells = json!({"type":"array","minItems":1,"maxItems":learn::MAX_CELLS,"items":named});
    let tuple = json!({"type":"array","minItems":1,"maxItems":learn::MAX_CELLS,"items":literal});
    let mut schema = object(json!({
        "abi": abi_schema(), "initial": {"anyOf":[literal,tuple]}, "state": state,
        "states":cells,"observe":cells,
        "max_states":{"type":"integer","minimum":1,"maximum":learn::MAX_STATES,
            "description":"Reachable state cap. Defaults to 64 for legacy scalar machines or 256 with states or observe."},
        "entry": literal, "private_stack": {"type": "boolean"}, "big_endian": {"type": "boolean"},
        "registers": regs, "result_register": literal, "link_register": literal,
        "memory": list(&object(json!({"address": literal, "width": ram_width, "value": literal}), &["address", "width", "value"]), learn::MAX_RESETS),
        "inputs": list(&input, learn::MAX_INPUTS),
        "handlers": list(literal, learn::MAX_HANDLERS), "assume_disjoint": list(literal, learn::MAX_HELPERS),
        "table": object(json!({"address": literal, "count": {"type": "integer", "minimum": 1, "maximum": learn::MAX_HANDLERS}}), &["address", "count"]),
    }), &["initial"]);
    let arities: Vec<_> = (1..=learn::MAX_CELLS).map(|n| {
        let size = json!({"type":"array","minItems":n,"maxItems":n});
        json!({"properties":{"initial":size,"states":size}})
    }).collect();
    schema["oneOf"] = json!([
        {"required":["state"],"not":{"required":["states"]},"properties":{"initial":literal}},
        {"required":["states"],"not":{"required":["state"]},"oneOf":arities}
    ]);
    schema
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ToolCall {
    name: String,
    #[serde(default = "empty_object")]
    arguments: Value,
    #[serde(rename = "_meta")]
    _meta: Option<Value>,
}

fn empty_object() -> Value { json!({}) }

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
struct FunctionTarget {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OptIr {
    ir: String,
    #[serde(default)]
    format: IrFormat,
    #[serde(default)]
    specialize: bool,
    #[serde(default)]
    simplify: bool,
    #[serde(default)]
    cse: bool,
    #[serde(default)]
    saturate: bool,
    #[serde(default)]
    probe: bool,
    #[serde(default)]
    smt_prune: bool,
    #[serde(default)]
    validate: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LearnMachine {
    contract: Value,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    include_initial_data: bool,
    #[serde(default)]
    format: Format,
}

fn inspect_options(name: &str, mut arguments: Value) -> Result<(String, InspectOptions), InvalidParams> {
    fn take<T: DeserializeOwned>(args: &mut serde_json::Map<String, Value>, key: &str) -> Result<Option<T>, InvalidParams> {
        args.remove(key).map(serde_json::from_value).transpose().map_err(|e| invalid(format!("{key}: {e}")))
    }
    let args = arguments.as_object_mut().ok_or_else(|| invalid("expected an object"))?;
    let max_functions = take::<usize>(args, "max_functions")?;
    let root_only = take::<bool>(args, "root_only")?;
    let assume_default_mxcsr = take(args, "assume_default_mxcsr")?.unwrap_or(false);
    let assume_aligned_loads = take(args, "assume_aligned_loads")?.unwrap_or(false);
    let (view, mem2reg) = if name == "specialize_function" { (None, false) } else {
        let view = take::<String>(args, "view")?;
        (view.as_deref().map(View::parse).transpose().map_err(invalid)?, take(args, "mem2reg")?.unwrap_or(false))
    };
    let (target, mut options) = match name {
        "decompile_pseudo" => {
            let Decompile { target, strict, verbose, smt_prune } = parse(arguments)?;
            if strict && smt_prune { return Err(invalid("smt_prune cannot be combined with strict")); }
            let mut options = InspectOptions::bound(InspectFormat::Pseudo, assume_default_mxcsr, assume_aligned_loads);
            options.pseudo_strict = strict;
            options.verbose = verbose;
            options.smt_prune = smt_prune;
            (target, options)
        }
        "export_ir" => {
            let FunctionTarget { target } = parse(arguments)?;
            (target, InspectOptions::bound(InspectFormat::IrJson, assume_default_mxcsr, assume_aligned_loads))
        }
        "slice_function" => {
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
        "specialize_function" => {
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
        _ => unreachable!("statically dispatched inspection tool"),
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

const MAX_INLINE_DEPTH: usize = 2;
const MAX_CHECK_STEPS: usize = crate::check::DEFAULT_REPLAY_STEPS;

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Check {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    ir: Option<String>,
    query: String,
    #[serde(default, deserialize_with = "present_string")]
    block: Option<String>,
    emit_seed: bool,
    use_caller_ranges: bool,
    max_steps: usize,
    max_blocks: usize,
    max_ops: usize,
    max_gates: usize,
    max_calls: usize,
    max_ticks: u64,
    max_table_bytes: usize,
    inline_depth: usize,
    format: Format,
    require_reachable: bool,
    synthesize: bool,
    private_stack: bool,
    ram: bool,
    assume_aligned_loads: bool,
    assume_default_mxcsr: bool,
}

impl Default for Check {
    fn default() -> Self {
        let limits = ir_sat::path::Limits::default();
        Self { target: None, ir: None, query: String::new(), block: None, emit_seed: false, use_caller_ranges:false, max_steps: MAX_CHECK_STEPS, max_blocks: limits.max_blocks,
            max_ops: limits.max_ops, max_gates: limits.max_gates, max_calls: limits.max_calls, max_ticks: limits.max_ticks,
            max_table_bytes: limits.max_table_cells, inline_depth: 0, private_stack: false, ram: false,
            assume_aligned_loads: false, assume_default_mxcsr: false, format: Format::Json, require_reachable: false, synthesize: false }
    }
}

impl Check {
    fn options(&self) -> Result<BoundOptions, InvalidParams> {
        if !(1..=MAX_CHECK_STEPS).contains(&self.max_steps) {
            return Err(invalid(format!("max_steps must be in 1..={MAX_CHECK_STEPS}")));
        }
        if self.inline_depth > MAX_INLINE_DEPTH { return Err(invalid(format!("inline_depth must be at most {MAX_INLINE_DEPTH}"))); }
        let limits = bounded_proof_limits(ir_sat::path::Limits {
            max_blocks: self.max_blocks, max_ops: self.max_ops, max_gates: self.max_gates,
            max_calls: self.max_calls, max_ticks: self.max_ticks, max_table_cells: self.max_table_bytes,
        })?;
        Ok(BoundOptions {
            limits,
            replay_steps: self.max_steps,
            inline_depth: self.inline_depth, private_stack: self.private_stack, ordinary_ram: self.ram,
            aligned: self.assume_aligned_loads, mxcsr: self.assume_default_mxcsr,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            emit_seed: self.emit_seed,
        })
    }
}

fn bounded_proof_limits(limits: ir_sat::path::Limits) -> Result<ir_sat::path::Limits, InvalidParams> {
    let caps = ir_sat::path::Limits::default();
    for (name, requested, cap) in [
        ("max_blocks", limits.max_blocks, caps.max_blocks), ("max_ops", limits.max_ops, caps.max_ops),
        ("max_gates", limits.max_gates, caps.max_gates), ("max_calls", limits.max_calls, caps.max_calls),
        ("max_table_bytes", limits.max_table_cells, caps.max_table_cells),
    ] {
        if !(1..=cap).contains(&requested) { return Err(invalid(format!("{name} must be in 1..={cap}"))); }
    }
    if !(1..=caps.max_ticks).contains(&limits.max_ticks) {
        return Err(invalid(format!("max_ticks must be in 1..={}", caps.max_ticks)));
    }
    Ok(limits)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Challenge {
    #[serde(alias = "selector")]
    target: String,
    observation: challenge::Observation,
    #[serde(default)]
    require_reachable: bool,
    #[serde(default)]
    format: Format,
    #[serde(default)]
    ram: bool,
    #[serde(default)]
    private_stack: bool,
    #[serde(default)]
    assume_aligned_loads: bool,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default, deserialize_with = "present_number")]
    max_blocks: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_ops: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_gates: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_calls: Option<usize>,
    #[serde(default, deserialize_with = "present_number")]
    max_ticks: Option<u64>,
    #[serde(default, deserialize_with = "present_number")]
    max_table_bytes: Option<usize>,
}

impl Challenge {
    fn limits(&self) -> Result<ir_sat::path::Limits, InvalidParams> {
        let defaults = ir_sat::path::Limits::default();
        bounded_proof_limits(ir_sat::path::Limits {
            max_blocks: self.max_blocks.unwrap_or(defaults.max_blocks),
            max_ops: self.max_ops.unwrap_or(defaults.max_ops),
            max_gates: self.max_gates.unwrap_or(defaults.max_gates),
            max_calls: self.max_calls.unwrap_or(defaults.max_calls),
            max_ticks: self.max_ticks.unwrap_or(defaults.max_ticks),
            max_table_cells: self.max_table_bytes.unwrap_or(defaults.max_table_cells),
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Why {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    kind: String,
    #[serde(default, deserialize_with = "present_string")]
    site: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    value: Option<String>,
    #[serde(default)]
    format: Format,
    #[serde(default)]
    ram: bool,
    #[serde(default)]
    private_stack: bool,
    #[serde(default)]
    assume_aligned_loads: bool,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    synthesize: bool,
    #[serde(default)]
    verify: bool,
}

fn selector(target: &str) -> Result<(), InvalidParams> {
    image_bytes::validate_selector(target).map_err(invalid)
}

fn function_target(target: Option<String>) -> Result<String, InvalidParams> {
    let target = target.ok_or_else(|| invalid("expected exactly one nonempty target or selector"))?;
    selector(&target)?;
    Ok(target)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadImageBytes { address: ImageAddress, length: usize }

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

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

pub(super) fn present_string<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<String>, D::Error> {
    String::deserialize(deserializer).map(Some)
}

pub(super) fn present_number<'de, D: Deserializer<'de>, T: Deserialize<'de>>(deserializer: D) -> Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

fn parse<T: DeserializeOwned>(value: Value) -> Result<T, InvalidParams> {
    if !value.is_object() { return Err(invalid("expected an object")); }
    serde_json::from_value(value).map_err(|e| invalid(e.to_string()))
}

fn has_index_metadata(name: &str) -> bool {
    !matches!(name, "read_image_bytes" | "opt_ir" | "eval_ir" | "learn_machine" | "compare_functions")
}

fn grouped_options(name: &str) -> bool {
    matches!(name, "check_assert" | "check_reach" | "check_bounds" | "check_depends_on" | "challenge_observation"
        | "explain_why" | "decompile_pseudo" | "export_ir" | "specialize_function" | "slice_function" | "opt_ir" | "eval_ir")
}

fn option_field(key: &str) -> bool {
    !matches!(key, "target" | "selector" | "ir" | "query" | "kind" | "site" | "value" | "observation"
        | "direction" | "seed" | "include_contracts" | "options")
}

// Keep subjects/selectors outside options. The original deny_unknown_fields
// deserializers still validate every option and enforce the same sandbox caps.
fn normalize_options(name: &str, arguments: &mut Value) -> Result<(), InvalidParams> {
    let Some(args) = arguments.as_object_mut() else { return Ok(()); };
    if name == "compare_functions" {
        let mut options = match args.remove("options") {
            None => serde_json::Map::new(),
            Some(Value::Object(fields)) => fields,
            Some(_) => return Err(invalid("options must be an object")),
        };
        let mut fields = std::mem::take(args);
        for key in ["left_ir", "right_ir"] {
            if let Some(value) = fields.remove(key) { args.insert(key.into(), value); }
        }
        for (key, value) in fields {
            if options.insert(key, value).is_some() { return Err(invalid("duplicate comparison option")); }
        }
        args.insert("options".into(), Value::Object(options));
    } else if grouped_options(name) && let Some(options) = args.remove("options") {
        let Value::Object(fields) = options else { return Err(invalid("options must be an object")); };
        for (key, value) in fields {
            if !option_field(&key) || args.insert(key, value).is_some() {
                return Err(invalid("invalid or duplicate option"));
            }
        }
    }
    Ok(())
}

fn call(params: Value, active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, cap: usize,
) -> Result<Value, InvalidParams> {
    let image = bound.map(|bound| bound.image);
    let ToolCall { name, mut arguments, .. } = parse(params)?;
    normalize_options(&name, &mut arguments)?;
    let mut index_metadata = has_index_metadata(&name);
    let include_contracts = index_metadata && arguments.as_object_mut()
        .and_then(|args| args.remove("include_contracts"))
        .map(|value| value.as_bool().ok_or_else(|| invalid("include_contracts must be a boolean")))
        .transpose()?.unwrap_or(false);
    let mut out = Bounded::new(cap);
    let mut query = |option: &str, arg: Option<&str>, format: Format, witness_limit, by_loss| {
        with_active(active, |active| active.session.query_with_presentation(option, arg, &mut out, QueryPresentation {
            hardware: crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa),
            json: format == Format::Json, overlay: overlay.value.as_ref(), trace: trace.map(|t| t.trace), witness_limit, by_loss,
            project: project.map(|(loaded, _)| *loaded),
        }))
    };
    let mut query_error = false;
    let result = match name.as_str() {
        "index_scorecard" if arguments.as_object().is_none_or(|a| !a.is_empty()) =>
            return Err(invalid("tool takes no arguments")),
        "trace_diff" => {
            let request: crate::trace_diff::Inline = parse(arguments)?;
            request.validate().map_err(invalid)?;
            request.write(active.as_mut().map(|a| &mut a.session), cap, &mut out)
        }
        "trace_audit" => {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct TraceAudit { #[serde(default)] format: Format }
            let request: TraceAudit = parse(arguments)?;
            with_active(active, |active| {
                let trace = trace.ok_or("trace_audit requires a startup trace")?;
                query_error = !crate::trace_audit::write(active.session.report_snapshot()?, trace.trace,
                    request.format == Format::Json, &mut out)?;
                Ok(())
            })
        }
        "audit" => {
            let request: audit::Request = parse(arguments)?;
            request.validate().map_err(invalid)?;
            for target in &request.functions { selector(target)?; }
            with_active(active, |active| request.execute(&mut active.session, bound, &mut out))
        }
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
            let options = object_query(&name, arguments)?;
            with_active(active, |active| {
                let hardware = crate::inspect::indexed_hardware(&active.session.header().semantic_contract.isa);
                options.run_bound_query(&mut active.session, &mut out, hardware, None,
                    overlay.value.as_ref(), trace.map(|t| t.trace), project.map(|(loaded, _)| *loaded))
            })
        }
        "open_breakdown" => {
            let OpenBreakdown { format, witness_limit, all_witnesses, by_loss } = parse(arguments)?;
            query("--open-breakdown", None, format, query_witness_limit(witness_limit, all_witnesses)?, by_loss)
        }
        "read_image_bytes" => {
            let ReadImageBytes { address, length } = parse(arguments)?;
            let address = match address {
                ImageAddress::Number(address) => address,
                ImageAddress::Hex(text) => image_bytes::parse_address(&text).ok_or_else(|| invalid("invalid guest address"))?,
            };
            image_bytes::check_length(length).map_err(invalid)?;
            if let Some(image) = image {
                let address = image.data_address(address).map_err(invalid)?;
                let preview = image.read(address, length).map_err(invalid)?;
                image_bytes::write_preview(&mut out, &preview, true).map_err(|error| error.to_string())
            } else {
                Err("no guest image was bound at MCP startup".into())
            }
        }
        "eval_function" => {
            let request: eval::SingleOptions = parse(arguments)?;
            request.validate().map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| eval::single(image, active.as_mut().map(|active| &mut active.session), &request))
                .and_then(|result| eval::write_json(&mut out, &result))
        }
        "eval_snapshot" => {
            let request: eval::SnapshotOptions = parse(arguments)?;
            match (image, trace) {
                (Some(image), Some(trace)) => request.evaluate(image, active.as_mut().map(|a| &mut a.session), trace.trace)
                    .and_then(|result| eval::write_json(&mut out, &result)),
                _ => Err("no trace and guest image were bound at MCP startup".into()),
            }
        }
        "eval_call_sites" => {
            let request: eval::BatchOptions = parse(arguments)?;
            request.validate().map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| with_active(active, |active| {
                    let result = eval::batch(image, &mut active.session, &request)?;
                    eval::write_json(&mut out, &result)
                }))
        }
        "check_reach" | "check_bounds" | "check_assert" | "check_depends_on" => {
            if name == "check_depends_on" && arguments.get("synthesize").is_some() {
                return Err(invalid("synthesis requires check_assert, check_bounds or check_reach"));
            }
            if name != "check_reach" && arguments.get("emit_seed").is_some() {
                return Err(invalid("emit_seed requires check_reach"));
            }
            if let Some(value) = arguments.get("use_caller_ranges")
                && (!matches!(name.as_str(),"check_reach" | "check_bounds") || value == true && arguments.get("ir").is_some()) {
                return Err(invalid("caller ranges require image-backed check_reach or check_bounds"));
            }
            let request: Check = parse(arguments)?;
            if request.emit_seed && (request.ir.is_some() || request.format != Format::Json) {
                return Err(invalid("emit_seed requires an image-backed JSON check_reach"));
            }
            if request.emit_seed && project.is_some() {
                return Err(invalid("emit_seed requires an image without project overrides"));
            }
            selector(&request.query)?;
            let settings = request.options()?;
            let flag = match name.as_str() {
                "check_reach" => "--reach",
                "check_bounds" => "--bounds",
                "check_assert" => "--assert",
                _ => "--depends-on",
            };
            let full;
            let query = if let Some(block) = &request.block {
                selector(block)?;
                if flag == "--reach" || block.contains(':') { return Err(invalid("use query alone for reach, or a single block selector")); }
                full = format!("{block}:{}", request.query);
                &full
            } else { &request.query };
            let status = if let Some(ir) = request.ir {
                index_metadata = false;
                if request.target.is_some() || settings.private_stack || settings.mxcsr || settings.aligned || settings.inline_depth != 0 {
                    return Err(invalid("inline IR cannot be combined with a function selector or guest contract flags"));
                }
                let parsed = standalone::inline(&ir).map_err(invalid)?;
                crate::check::check_inline(&mut out, parsed, flag, query, settings, request.format)
            } else {
                let target = function_target(request.target)?;
                bound.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|bound| {
                    let index = if request.use_caller_ranges {
                        Some(active.as_mut().ok_or("no active index; use --index at startup")?.session.report_snapshot()?)
                    } else { None };
                    bound.check(&mut out, target.as_str().into(), (flag, query), settings, request.format, index)
                })
            };
            match status {
                Ok(crate::check::ReportStatus::Verdict(_)) => Ok(()),
                Ok(crate::check::ReportStatus::QueryError(_)) if request.format == Format::Json => {
                    query_error = true;
                    Ok(())
                }
                Ok(crate::check::ReportStatus::QueryError(reason)) | Err(reason) => {
                    query_error = true;
                    crate::check::write_analysis_error(&mut out, request.format, &reason)
                }
            }
        }
        "challenge_observation" => {
            let request: Challenge = parse(arguments)?;
            let limits = request.limits()?;
            let Challenge { target, observation, require_reachable, format, ram, private_stack,
                assume_aligned_loads: aligned, assume_default_mxcsr: mxcsr, .. } = request;
            selector(&target)?;
            let request = challenge::Request { observation, require_reachable };
            request.validate().map_err(invalid)?;
            let settings = BoundOptions { limits, private_stack, ordinary_ram: ram, aligned, mxcsr, ..BoundOptions::default() };
            let evidence = challenge::Evidence { trace: trace.map(|t| t.trace), overlay: overlay.value.as_ref() };
            bound.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|bound| challenge::bound(bound, target.as_str().into(), request, evidence, settings))
                .and_then(|report| report.write(&mut out, format == Format::Json).map(|_| ()))
        }
        "explain_why" => {
            let Why { target, kind, site, value, format, ram, private_stack, synthesize, verify,
                assume_aligned_loads: aligned, assume_default_mxcsr: mxcsr } = parse(arguments)?;
            if let Some(target) = &target {
                selector(target)?;
                why::validate_target(target).map_err(invalid)?;
            }
            if let Some(site) = &site { selector(site)?; }
            if let Some(value) = &value { selector(value)?; }
            let request = why::Request { kind: why::Kind::parse(&kind).map_err(invalid)?,
                site: site.as_deref(), value: value.as_deref(), verify };
            if verify && trace.is_none() { return Err(invalid("verify requires a startup trace")); }
            if synthesize && request.value.is_none() { return Err(invalid("synthesis requires SMT bounds")); }
            request.validate().map_err(invalid)?;
            if target.is_none() && !(matches!(request.kind, why::Kind::IndirectSite)
                && request.site.and_then(why::pc_selector).is_some()) {
                return Err(invalid("a function selector is required except for an indirect site PC"));
            }
            let settings = BoundOptions { private_stack, ordinary_ram: ram, aligned, mxcsr, synthesize, ..BoundOptions::default() };
            let report = if matches!(request.kind, why::Kind::IndirectSite) && bound.is_none() {
                active.as_mut().ok_or_else(|| "indirect-site requires a startup index".to_owned())
                    .and_then(|active| why::indirect::report(&mut active.session, target.as_deref(),
                        request.site.expect("validated site"), trace.map(|t| t.trace), verify))
            } else {
                bound.ok_or_else(|| "no guest image was bound at MCP startup".into())
                    .and_then(|bound| why::bound(bound, active.as_mut().map(|a| &mut a.session), target.as_deref().map(Into::into), request, settings,
                        trace.map(|t| t.trace)))
            };
            report.and_then(|report| why::write(&mut out, report, format, active.as_ref().map(|a| &a.session)))
        }
        "decompile_pseudo" | "export_ir" | "slice_function" | "specialize_function" => {
            let (target, options) = inspect_options(&name, arguments)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|image| {
                let proved = project.map(|(_, proved)| proved.as_ref()).transpose().map_err(Clone::clone)?;
                let mut resources = inspection::Resources {
                    index: None, project: project.map(|(project, _)| *project), proved,
                    overlay: overlay.value.as_ref(), trace,
                };
                let mut session = None;
                if let Some(active) = active {
                    image.check_index(active.session.header())?;
                    if !options.directional_or_specialized() {
                        if active.callees.is_none() {
                            let snapshot = active.session.report_snapshot()?;
                            let header = &snapshot.header;
                            active.callees = Some(ir_report::brief::CalleeIndex::from_snapshot(
                                snapshot, image.digest(), &header.semantic_contract.isa, &header.semantic_contract.abi)?);
                        }
                        resources.index = active.callees.as_ref();
                    }
                    session = Some(&mut active.session);
                }
                inspection::render(&mut out, image, session, &target, options, resources)
            })
        }
        "compare_functions" => {
            let request: crate::compare::Inline = parse(arguments)?;
            request.write(&mut out).map_err(invalid)?;
            Ok(())
        }
        "opt_ir" => {
            let OptIr { ir, format, specialize, simplify, cse, saturate, probe, smt_prune, validate } = parse(arguments)?;
            let (function, _) = standalone::inline(&ir).map_err(invalid)?;
            opt::optimize(function, opt::Passes { specialize, simplify, cse, saturate, probe, smt_prune }, validate)
                .and_then(|optimized| write_optimization(optimized, &mut out, format, &mut query_error))
        }
        "eval_ir" => {
            let request: eval::standalone_eval::IrRequest = parse(arguments)?;
            let (report, format) = request.run(image).map_err(invalid)?;
            if format == Format::Json { eval::write_json(&mut out, &report) }
            else { eval::write_text(&mut out, &report).map_err(|e| e.to_string()) }
        }
        "scaffold_machine" => {
            let request: learn::scaffold::Request = parse(arguments)?;
            let selected = request.validate().map_err(invalid)?;
            with_active(active, |active| selected.write(&mut active.session, &mut out))
        }
        "learn_machine" => {
            let LearnMachine { contract, assume_default_mxcsr, include_initial_data, format } = parse(arguments)?;
            let contract = learn::Contract::inline(contract, image).map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| contract.write_bound(&mut out, image, assume_default_mxcsr, include_initial_data, format))
        }
        "annotate_symbol" | "define_struct" | "add_site_note" => {
            overlay.write(&name, arguments, active.as_mut().map(|active| &mut active.session), image)?;
            writeln!(out, "overlay updated").map_err(|e| e.to_string())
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
                    options.run_bound_query(&mut active.session, &mut out, hardware, None,
                        overlay.value.as_ref(), trace.map(|t| t.trace), project.map(|(loaded, _)| *loaded))
                })
            }
        }
        "index_scorecard" => with_active(active, |active| active.write_scorecard(&mut out)),
        _ => return Err(invalid("unknown tool")),
    };
    let is_error = query_error || result.is_err();
    if let Err(message) = result {
        out = Bounded::new(cap);
        out.extend(message.as_bytes());
    }
    let metadata = active.as_ref().filter(|_| index_metadata).map(|active|
        active.metadata(include_contracts || name == "index_stats"));
    let output = out.text();
    let text = serde_json::to_string(&ToolOutput {
        metadata, output, truncated: output.len() < out.original_bytes, original_bytes: out.original_bytes,
    }).map_err(|_| (-32603, "Could not encode tool result".into()))?;
    Ok(json!({"isError": is_error, "content": [{"type": "text", "text": text}]}))
}

pub(super) fn write_optimization(optimized: opt::OptOutput, out: &mut impl Write, format: IrFormat,
    is_error: &mut bool) -> Result<(), String> {
    // A refutation already wrote its witness. Returning Err would discard it.
    *is_error = matches!(optimized.write(out, format)?, opt::Outcome::Refuted(_));
    Ok(())
}

fn with_active(active: &mut Option<Active>, f: impl FnOnce(&mut Active) -> Result<(), String>) -> Result<(), String> {
    f(active.as_mut().ok_or("no active index; use --index at startup")?)
}

#[derive(Serialize)]
struct ToolOutput<'a> {
    metadata: Option<IndexMetadata<'a>>,
    output: &'a str,
    truncated: bool,
    original_bytes: usize,
}

#[derive(Serialize)]
struct IndexMetadata<'a> {
    sha1: &'a str,
    isa: &'a str,
    abi: &'a str,
    view: &'static str,
    contracts_sha256: &'a str,
    contracts_count: usize,
    observed_vptr_stability: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    contracts: Option<&'a [String]>,
}

impl<'a> IndexMetadata<'a> {
    fn new(header: &'a Header, contracts_sha256: &'a str, full: bool) -> Self {
        let semantic = &header.semantic_contract;
        Self { sha1: &semantic.sha1, isa: &semantic.isa, abi: &semantic.abi, view: semantic.view.as_str(),
            observed_vptr_stability: semantic.assumptions.observed_vptr_stability,
            contracts_sha256, contracts_count: header.contracts.len(), contracts: full.then_some(header.contracts.as_slice()) }
    }
}

struct Bounded {
    cap: usize,
    bytes: Vec<u8>,
    original_bytes: usize,
}

impl Bounded {
    fn new(cap: usize) -> Self { Self { cap, bytes: Vec::new(), original_bytes: 0 } }

    fn extend(&mut self, bytes: &[u8]) {
        let take = bytes.len().min(self.cap - self.bytes.len());
        self.bytes.extend_from_slice(&bytes[..take]);
        self.original_bytes = self.original_bytes.saturating_add(bytes.len());
    }

    fn text(&self) -> &str {
        std::str::from_utf8(&self.bytes).unwrap_or_else(|e| {
            // Query renderers write UTF-8. The byte limit can split its last scalar.
            std::str::from_utf8(&self.bytes[..e.valid_up_to()]).unwrap_or_default()
        })
    }
}

impl Write for Bounded {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.extend(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}
