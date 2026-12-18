//! Newline-delimited MCP stdio transport over startup-bound resources.
use std::{fs, io::{self, BufRead, Write}};

use ir_analysis::project::{Project, ProvedBodies};
use ir_index::{Header, WorkspaceSession, display::contracts_sha256};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::check::BoundImage;
use crate::eval;
use crate::format::IrFormat;
use crate::image_bytes;
use crate::opt;


mod audit;
mod check;
mod evaluate;
mod explain;
mod inspect;
mod learn;
mod overlay;
mod query;
mod runtime;
mod schema;
mod standalone;
mod startup;

pub(super) use startup::run;

pub(super) const USAGE: &str = "\
Usage: custom-ir mcp [--index PATH [--cache PATH]] [((--pe|--elf|--n64) PATH | --real [PATH])] [--max-output-bytes N]
                     [--project PATH] [--overlay PATH [--writable-overlay]] [--trace FILE [--trace-base HEX] [--snapshot FILE]]
                     [--allow-live-runtime]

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
runtime_plan_probes uses only a startup --index and does not run an executable.
--allow-live-runtime executes the startup --elf as a real Linux x86-64 OS process
with supplied arguments. This is not a filesystem sandbox. Trust the executable and arguments.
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
const PROTOCOL_VERSION: &str = "2025-11-25";

#[allow(clippy::too_many_arguments)]
fn serve_requests(mut input: impl BufRead, mut out: impl Write, active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project_data: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>, cap: usize,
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
            respond(content, active, bound, project_data, overlay, trace, live, cap)
        };
        if let Some(response) = response {
            serde_json::to_writer(&mut out, &response).map_err(|e| e.to_string())?;
            out.write_all(b"\n").and_then(|()| out.flush()).map_err(|e| e.to_string())?;
        }
    }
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

#[allow(clippy::too_many_arguments)]
fn respond(line: &[u8], active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>, cap: usize,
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
        "tools/list" => Ok(schema::tools(overlay.writable(), active.is_some(), live.is_some())),
        "tools/call" => call(params, active, bound, project, overlay, trace, live, cap),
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


fn selector(target: &str) -> Result<(), InvalidParams> {
    image_bytes::validate_selector(target).map_err(invalid)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FunctionTarget {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
}

fn function_target(target: Option<String>) -> Result<String, InvalidParams> {
    let target = target.ok_or_else(|| invalid("expected exactly one nonempty target or selector"))?;
    selector(&target)?;
    Ok(target)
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

// Nested results distinguish invalid JSON-RPC parameters from a tool error
// that belongs in the bounded output envelope.
type ToolResult = Result<Result<(), String>, InvalidParams>;

struct ToolContext<'a, 'guest, 'elf> {
    active: &'a mut Option<Active>,
    bound: Option<&'a BoundImage<'guest, 'elf>>,
    project: Option<&'a (&'a Project, Result<ProvedBodies, String>)>,
    overlay: &'a mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'a>>,
    cap: usize,
    out: Bounded,
    query_error: bool,
    index_metadata: bool,
}

#[allow(clippy::too_many_arguments)]
fn call(params: Value, active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&(&Project, Result<ProvedBodies, String>)>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>, cap: usize,
) -> Result<Value, InvalidParams> {
    let ToolCall { name, mut arguments, .. } = parse(params)?;
    normalize_options(&name, &mut arguments)?;
    let index_metadata = has_index_metadata(&name);
    let include_contracts = index_metadata && arguments.as_object_mut()
        .and_then(|args| args.remove("include_contracts"))
        .map(|value| value.as_bool().ok_or_else(|| invalid("include_contracts must be a boolean")))
        .transpose()?.unwrap_or(false);
    let mut context = ToolContext { active, bound, project, overlay, trace, cap, out: Bounded::new(cap),
        query_error: false, index_metadata };
    let result = match name.as_str() {
        "trace_diff" | "trace_audit" | "audit" => audit::run(&name, arguments, &mut context)?,
        "find_symbols" | "query_function" | "query_call_sites" | "index_stats" | "query_field_accesses"
        | "query_field_deps" | "query_layout" | "query_touches" | "open_breakdown" | "query_index" | "index_scorecard" =>
            query::run(&name, arguments, &mut context)?,
        "read_image_bytes" | "eval_function" | "eval_snapshot" | "eval_call_sites" =>
            evaluate::run(&name, arguments, &mut context)?,
        "check_reach" | "check_bounds" | "check_assert" | "check_depends_on" =>
            check::run(&name, arguments, &mut context)?,
        "challenge_observation" | "explain_why" => explain::run(&name, arguments, &mut context)?,
        "decompile_pseudo" | "export_ir" | "slice_function" | "specialize_function" =>
            inspect::run(&name, arguments, &mut context)?,
        "compare_functions" | "opt_ir" | "eval_ir" => standalone::run(&name, arguments, &mut context)?,
        "scaffold_machine" | "learn_machine" => learn::run(&name, arguments, &mut context)?,
        "runtime_plan_probes" | "runtime_probe" | "runtime_diff_exec" | "runtime_diverge" =>
            runtime::run(&name, arguments, &mut context, live)?,
        "annotate_symbol" | "define_struct" | "add_site_note" => {
            let image = context.bound.map(|bound| bound.image);
            context.overlay.write(&name, arguments, context.active.as_mut().map(|active| &mut active.session), image)?;
            writeln!(context.out, "overlay updated").map_err(|e| e.to_string())
        }
        _ => return Err(invalid("unknown tool")),
    };
    let ToolContext { active, mut out, query_error, index_metadata, .. } = context;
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
