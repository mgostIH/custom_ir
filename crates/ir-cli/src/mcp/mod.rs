//! Newline-delimited MCP stdio transport over startup-bound resources.
use std::{fs, io::{self, BufRead, Write}};

use ir_analysis::project::Project;
use ir_index::{Header, WorkspaceSession, display::contracts_sha256};
use ir_workbench::workspace::{GenerationId, IndependentIndex, PinnedIndex};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::check::BoundImage;
use crate::eval;
#[cfg(test)]
use crate::format::IrFormat;
use crate::image_bytes;
#[cfg(test)]
use crate::opt;

use registry::{Metadata, Options, StartupCapabilities, ToolSpec};

mod check;
mod compare;
mod evaluate;
mod explain;
mod inspect;
mod overlay;
mod patch;
mod query;
mod registry;
mod schema;
mod startup;

pub(super) use startup::run;

pub(super) const USAGE: &str = r#"Serve the 12 analysis tools over MCP on stdin and stdout.

Usage: custom-ir mcp [--index FILE [--cache FILE]] [--project DIR]
                     [--elf FILE | --pe FILE | --n64 FILE | --real [PATH]]
                     [--base HEX|auto] [--assume-default-mxcsr]
                     [--trace FILE [--trace-base HEX] [--snapshot FILE]]
                     [--overlay FILE [--writable-overlay]] [--writable-patches]
                     [--max-output-bytes N]

List tools without loading any files:
  printf '%s\n' '{"jsonrpc":"2.0","id":1,"method":"tools/list"}' | custom-ir mcp

Tools (10 bare, 12 with image + writable overlay):
  find_symbols, query_index, disasm, read_image, inspect, explain_why,
  slice, annotate (--writable-overlay), eval, compare, check, patch (image).

Choose resources at startup.
  --index FILE       Open a read-only index. Use a matching image for mixed
                     analysis.
  --cache FILE       Require this QIDX cache to match --index. No fallback.
  --elf, --pe        Load an x86-64 ELF or PE image.
  --n64 FILE         Load an N64 ROM.
  --real [PATH]      Load a GBA ROM or a directory with a matched ROM and ELF.
  --base HEX         Set the load address for PIE or PE. Without a trace,
                     PIE defaults to 0x555555554000 and PE to its preferred base.
  --trace FILE       Bind runtime observations to the image or index.
  --trace-base HEX   With --index and --trace but no static image, supply a
                     missing index base or confirm the recorded one.
  --snapshot FILE    Attach snapshots to --trace.
  --project DIR      Load project facts (and v5 receipts with an image).
                     N64 projects with immutable-boot-ranges need custom-ir n64.
  --assume-default-mxcsr
                     Assume default x86 MXCSR controls for receipt admission
                     only. Tool calls set assume_default_mxcsr explicitly.

Writes are off by default; live runtime execution is not served over MCP.
  --overlay FILE     Read presentation names and notes instead of the project's
                     overlay.json. Requires an image or index.
  --writable-overlay Enable annotate (atomic overlay edits and assumptions).
  --writable-patches Enable named patch files under patches/ in --project DIR
                     or beside --overlay FILE. Also enabled by --project with
                     --writable-overlay. The image is not edited.

Requests: send one JSON-RPC object per line (no Content-Length frames).
Limit: 1 MiB per line, plus up to 2 MiB of hex digits for eval.memory.
Results: parse content[0].text as JSON ({output, metadata, patch?, truncated,
original_bytes}). Check isError and the tool's own verdict.
  --max-output-bytes N
                     Cap unescaped output at N bytes (default 65536, min 1,
                     max 4194304). Metadata and framing do not count.
Index metadata is compact by default; use initialize (_meta["custom-ir/index"])
or include_contracts: true for full contracts."#;

const MAX_LINE: usize = 1 << 20;
const MAX_EVAL_LINE: usize = MAX_LINE + 2 * eval::MAX_MEMORY_BYTES;
const PROTOCOL_VERSION: &str = "2025-11-25";

#[allow(clippy::too_many_arguments)]
fn serve_requests(mut input: impl BufRead, mut out: impl Write, generation: GenerationId,
    active: &mut Option<Active<'_>>, bound: Option<&BoundImage<'_, '_>>,
    project_data: Option<&Project>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>,
    revisions: &mut patch::RevisionStore, cap: usize,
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
            Some(rpc_error(Value::Null, -32700, "Request line exceeds 3 MiB including eval memory; reduce the request size"))
        } else if content.len() <= MAX_LINE && content.iter().all(u8::is_ascii_whitespace) {
            None
        } else {
            respond(content, generation.get(), active, bound, project_data, overlay, trace, revisions, cap)
        };
        if let Some(response) = response {
            serde_json::to_writer(&mut out, &response).map_err(|e| e.to_string())?;
            out.write_all(b"\n").and_then(|()| out.flush()).map_err(|e| e.to_string())?;
        }
    }
}

pub(super) enum Archive<'a> {
    /// Generation-pinned archive matching the workspace image (or standalone index).
    Bound(PinnedIndex<'a>),
    /// Explicitly independent query-only archive; ineligible for editing or mixed analysis.
    Independent(IndependentIndex),
}

struct Active<'a> {
    archive: Archive<'a>,
    contracts_sha256: String,
    scorecard: Option<Vec<u8>>,
    callees: Option<ir_report::brief::CalleeIndex>,
}

const INDEPENDENT_REJECT: &str =
    "independent query-only archive does not match the index binding for the active image; cannot be used for editing or mixed image analysis";

impl<'a> Active<'a> {
    fn open(path: &str, cache: Option<&str>) -> Result<WorkspaceSession, String> {
        fn regular(path: &str) -> Result<(), String> {
            if fs::metadata(path).map_err(|e| format!("{path:?}: {e}"))?.is_file() {
                Ok(())
            } else {
                Err(format!("{path:?}: expected a regular file"))
            }
        }
        regular(path)?;
        if let Some(cache) = cache { regular(cache)?; }
        crate::query::open(path, cache)
    }

    fn new(archive: Archive<'a>) -> Result<Self, String> {
        let contracts_sha256 = contracts_sha256(archive_header(&archive)).map_err(|error| error.to_string())?;
        Ok(Self { archive, scorecard: None, callees: None, contracts_sha256 })
    }

    pub(super) fn header(&self) -> &Header {
        archive_header(&self.archive)
    }

    pub(super) fn is_bound(&self) -> bool {
        matches!(self.archive, Archive::Bound(_))
    }

    pub(super) fn report_snapshot(&mut self) -> Result<&ir_index::Index, String> {
        match &mut self.archive {
            Archive::Bound(pinned) => pinned.report_snapshot(),
            Archive::Independent(_) => Err(INDEPENDENT_REJECT.into()),
        }
    }

    pub(super) fn execute_bound(
        &mut self,
        query: &ir_index::ValidatedQuery,
        presentation: ir_index::QueryPresentation<'_>,
        out: impl Write,
    ) -> Result<(), String> {
        match &mut self.archive {
            Archive::Bound(pinned) => pinned.execute_bound(query, presentation, out),
            Archive::Independent(independent) => independent.execute_bound(query, presentation, out),
        }
    }

    pub(super) fn with_bound_session<R>(&mut self, f: impl FnOnce(&mut WorkspaceSession) -> R) -> Result<R, String> {
        match &mut self.archive {
            Archive::Bound(pinned) => Ok(pinned.with_session(f)),
            Archive::Independent(_) => Err(INDEPENDENT_REJECT.into()),
        }
    }

    fn metadata(&self, full: bool) -> IndexMetadata<'_> {
        IndexMetadata::new(self.header(), &self.contracts_sha256, full)
    }

    fn write_scorecard(&mut self, out: &mut impl Write) -> Result<(), String> {
        if self.scorecard.is_none() {
            let mut bytes = Vec::new();
            let card = match &mut self.archive {
                Archive::Bound(pinned) => pinned.scorecard()?,
                Archive::Independent(independent) => independent.scorecard()?,
            };
            crate::scorecard::emit(&card, &mut bytes).map_err(|e| e.to_string())?;
            self.scorecard = Some(bytes);
        }
        out.write_all(self.scorecard.as_deref().unwrap_or_default()).map_err(|e| e.to_string())
    }
}

fn archive_header<'a>(archive: &'a Archive<'_>) -> &'a Header {
    match archive {
        Archive::Bound(pinned) => pinned.header(),
        Archive::Independent(independent) => independent.header(),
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
fn respond(line: &[u8], generation: u64, active: &mut Option<Active<'_>>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&Project>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>,
    revisions: &mut patch::RevisionStore, cap: usize,
) -> Option<Value> {
    let RequestValue(mut request, duplicate) = match serde_json::from_slice(line) {
        Ok(request) => request,
        Err(_) => return Some(rpc_error(Value::Null, -32700, "Parse error")),
    };
    // Keep the original framing budget for everything except valid eval memory hex.
    // The evaluator enforces the decoded aggregate cap independently.
    if line.len() > MAX_LINE {
        let params = &request["params"];
        let valid_memory = || params["arguments"]["memory"].as_array().into_iter().flatten()
            .filter_map(|s| eval::inline_memory_size(s.as_str()?).ok())
            .sum::<usize>().min(eval::MAX_MEMORY_BYTES);
        if request["method"] != "tools/call" || params["name"] != "eval" || line.len() > MAX_LINE + 2 * valid_memory() {
            return Some(rpc_error(Value::Null, -32700, "Request line exceeds 1 MiB excluding valid eval memory hex; reduce the request size"));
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
            Some(version @ ("2024-11-05" | "2025-06-18" | PROTOCOL_VERSION)) => Ok(initialized(version, generation, active.as_ref())),
            Some(_) => Ok(initialized(PROTOCOL_VERSION, generation, active.as_ref())),
            None => Err(invalid("initialize requires a string protocolVersion")),
        },
        "ping" | "tools/list" if !params.is_object() => Err(invalid("params must be an object")),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(schema::tools(&StartupCapabilities {
            indexed: active.is_some(), targeted: bound.is_some(), writable: overlay.writable(),
        })),
        "tools/call" => call(params, active, bound, project, overlay, trace, revisions, cap),
        _ => Err((-32601, "Method not found".into())),
    };
    Some(match result {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err((code, message)) => rpc_error(id, code, &message),
    })
}

fn initialized(version: &str, generation: u64, active: Option<&Active<'_>>) -> Value {
    let mut result = json!({ "protocolVersion": version, "capabilities": {"tools": {}},
        "serverInfo": {"name": "custom-ir", "version": env!("CARGO_PKG_VERSION")},
        "_meta": {"custom-ir/workspace": {"generation": generation}} });
    if let Some(active) = active {
        result["_meta"]["custom-ir/index"] = json!(active.metadata(true));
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

fn option_field(key: &str) -> bool {
    !matches!(key, "target" | "selector" | "revision_id" | "ir" | "query" | "kind" | "site" | "value"
        | "direction" | "seed" | "include_contracts" | "options")
}

// Keep subjects/selectors outside options. The deny_unknown_fields deserializers
// still validate every option and enforce the same sandbox caps.
fn normalize_options(options: Options, arguments: &mut Value) -> Result<(), InvalidParams> {
    let Some(args) = arguments.as_object_mut() else { return Ok(()); };
    if options == Options::Comparison {
        let mut opts = match args.remove("options") {
            None => serde_json::Map::new(),
            Some(Value::Object(fields)) => fields,
            Some(_) => return Err(invalid("options must be an object")),
        };
        let mut fields = std::mem::take(args);
        for key in ["left_ir", "right_ir", "left", "right", "revision_id"] {
            if let Some(value) = fields.remove(key) { args.insert(key.into(), value); }
        }
        for (key, value) in fields {
            if opts.insert(key.clone(), value).is_some() {
                return Err(invalid(format!("duplicate comparison option {key:?}")));
            }
        }
        args.insert("options".into(), Value::Object(opts));
    } else if options == Options::Grouped && let Some(opts) = args.remove("options") {
        let Value::Object(fields) = opts else { return Err(invalid("options must be an object")); };
        for (key, value) in fields {
            if !option_field(&key) {
                return Err(invalid(format!("invalid grouped option {key:?}; pass it directly in arguments, not inside options")));
            }
            if args.insert(key.clone(), value).is_some() {
                return Err(invalid(format!("duplicate option {key:?}")));
            }
        }
    }
    Ok(())
}

// Nested results distinguish invalid JSON-RPC parameters from a tool error
// that belongs in the bounded output envelope.
type ToolResult = Result<Result<(), String>, InvalidParams>;

struct ToolContext<'a, 'index, 'elf> {
    spec: &'static ToolSpec,
    active: &'a mut Option<Active<'index>>,
    bound: Option<&'a BoundImage<'a, 'elf>>,
    project: Option<&'a Project>,
    overlay: &'a mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'a>>,
    revisions: &'a mut patch::RevisionStore,
    cap: usize,
    query_error: bool,
    index_metadata: bool,
    patch_meta: Option<Value>,
    out: Bounded,
}

#[allow(clippy::too_many_arguments)]
fn call(params: Value, active: &mut Option<Active<'_>>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&Project>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>,
    revisions: &mut patch::RevisionStore, cap: usize,
) -> Result<Value, InvalidParams> {
    let ToolCall { name, mut arguments, .. } = parse(params)?;
    let spec = registry::specs().iter().find(|spec| spec.name == name)
        .filter(|spec| spec.startup_allowed(overlay.writable(), bound.is_some()))
        .ok_or_else(|| invalid("unknown tool"))?;
    normalize_options(spec.options, &mut arguments)?;
    let index_metadata = spec.metadata != Metadata::None;
    let include_contracts = index_metadata && arguments.as_object_mut()
        .and_then(|args| args.remove("include_contracts"))
        .map(|value| value.as_bool().ok_or_else(|| invalid("include_contracts must be a boolean")))
        .transpose()?.unwrap_or(false);
    let mut context = ToolContext { spec, active, bound, project, overlay, trace, revisions, cap,
        out: Bounded::new(cap), query_error: false, index_metadata, patch_meta: None };
    let result = spec.invoke(arguments, &mut context)?;
    let ToolContext { active, mut out, query_error, index_metadata, patch_meta, .. } = context;
    let is_error = query_error || result.is_err();
    if let Err(message) = result {
        out = Bounded::new(cap);
        out.extend(message.as_bytes());
    }
    let metadata = active
        .as_ref()
        .filter(|active| index_metadata && (spec.requires_index() || active.is_bound()))
        .map(|active| active.metadata(include_contracts));
    let output = out.text();
    let text = serde_json::to_string(&ToolOutput {
        metadata, patch: patch_meta, output, truncated: !is_error && output.len() < out.original_bytes, original_bytes: out.original_bytes,
    }).map_err(|_| (-32603, "Could not encode tool result".into()))?;
    Ok(json!({"isError": is_error, "content": [{"type": "text", "text": text}]}))
}

#[cfg(test)]
pub(super) fn write_optimization(optimized: opt::OptOutput, out: &mut impl Write, format: IrFormat,
    is_error: &mut bool) -> Result<(), String> {
    // A refutation already wrote its witness. Returning Err would discard it.
    *is_error = matches!(optimized.write(out, format)?, opt::Outcome::Refuted(_));
    Ok(())
}

#[derive(Serialize)]
struct ToolOutput<'a> {
    metadata: Option<IndexMetadata<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    patch: Option<Value>,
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
