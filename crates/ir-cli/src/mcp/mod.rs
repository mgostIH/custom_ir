//! Newline-delimited MCP stdio transport over startup-bound resources.
use std::{fs, io::{self, BufRead, Write}};

use ir_analysis::project::Project;
use ir_index::{Header, WorkspaceSession, display::contracts_sha256};
use ir_workbench::workspace::{GenerationId, IndependentIndex, PinnedIndex};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::check::BoundImage;
use crate::eval;
use crate::format::IrFormat;
use crate::image_bytes;
use crate::opt;

use registry::{Metadata, Options, StartupCapabilities, ToolSpec};


mod audit;
mod check;
mod evaluate;
mod explain;
mod inspect;
mod learn;
mod overlay;
mod patch;
mod proof;
mod query;
mod registry;
mod runtime;
mod schema;
mod standalone;
mod startup;

pub(super) use startup::run;

pub(super) const USAGE: &str = "\
Usage: custom-ir mcp [--index PATH [--cache PATH]] [((--pe|--elf|--n64) PATH | --real [PATH] | --rom PATH)] [--max-output-bytes N]
                     [--project PATH] [--assume-default-mxcsr] [--overlay PATH [--writable-overlay]] [--writable-patches] [--trace FILE [--trace-base HEX] [--snapshot FILE]]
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
--project binds one immutable v5 proof session or an inspection project to
an ELF, PE, GBA or N64 startup image. N64 immutable-boot-ranges require inspection.
--writable-patches requires --project DIR or --overlay PATH to persist named patch sets.
Overlay tools write only with --overlay PATH and --writable-overlay at startup.
runtime_plan_probes uses only a startup --index and does not run an executable.
--assume-default-mxcsr binds the startup Receipt v5 session policy only; per-call tools
(check_*, proof_compare, decompile_pseudo, eval_*) still require explicit assume_default_mxcsr: true.
--allow-live-runtime enables live execution: --elf as a real Linux x86-64 process
(with supplied arguments), --rom / --real under ir-mgba-adapter, or backend \"gdb\"
attached via ir-gdb-adapter for --elf, --pe, --n64, --rom, or --real.
This is not a filesystem sandbox. Trust the executable and arguments.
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
fn serve_requests(mut input: impl BufRead, mut out: impl Write, generation: GenerationId,
    active: &mut Option<Active<'_>>, bound: Option<&BoundImage<'_, '_>>,
    project_data: Option<&Project>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>,
    gba_rom: Option<crate::runtime::GbaLiveImage<'_>>,
    gdb_extra: Option<crate::runtime::GdbExtraImage<'_>>,
    revisions: &mut patch::RevisionStore, cap: usize,
) -> Result<(), String> {
    let mut sessions = crate::runtime::session::SessionManager::new();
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
            respond(content, generation.get(), active, bound, project_data, overlay, trace, live, gba_rom, gdb_extra, &mut sessions, revisions, cap)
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
    /// Same-target PIE runtime archive with independent placement base (runtime probes only).
    PieRuntime(&'a mut WorkspaceSession),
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
            Archive::PieRuntime(session) => session.report_snapshot(),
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
            Archive::PieRuntime(session) => session.execute_bound(query, presentation, out),
        }
    }

    pub(super) fn with_bound_session<R>(&mut self, f: impl FnOnce(&mut WorkspaceSession) -> R) -> Result<R, String> {
        match &mut self.archive {
            Archive::Bound(pinned) => Ok(pinned.with_session(f)),
            Archive::Independent(_) | Archive::PieRuntime(_) => Err(INDEPENDENT_REJECT.into()),
        }
    }

    pub(super) fn with_runtime_session<R>(&mut self, f: impl FnOnce(&mut WorkspaceSession) -> R) -> Result<R, String> {
        match &mut self.archive {
            Archive::Bound(pinned) => Ok(pinned.with_session(f)),
            Archive::PieRuntime(session) => Ok(f(session)),
            Archive::Independent(_) => Err(INDEPENDENT_REJECT.into()),
        }
    }

    fn metadata(&self, full: bool) -> IndexMetadata<'_> {
        IndexMetadata::new(self.header(), &self.contracts_sha256, full)
    }

    fn write_scorecard(&mut self, out: &mut impl Write) -> Result<(), String> {
        // Retain the encoded summary for repeated requests.
        if self.scorecard.is_none() {
            let mut bytes = Vec::new();
            let card = match &mut self.archive {
                Archive::Bound(pinned) => pinned.scorecard()?,
                Archive::Independent(independent) => independent.scorecard()?,
                Archive::PieRuntime(session) => session.scorecard()?,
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
        Archive::PieRuntime(session) => session.header(),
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
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>,
    gba_rom: Option<crate::runtime::GbaLiveImage<'_>>, gdb_extra: Option<crate::runtime::GdbExtraImage<'_>>,
    sessions: &mut crate::runtime::session::SessionManager,
    revisions: &mut patch::RevisionStore, cap: usize,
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
            Some(version @ ("2024-11-05" | "2025-06-18" | PROTOCOL_VERSION)) => Ok(initialized(version, generation, active.as_ref())),
            Some(_) => Ok(initialized(PROTOCOL_VERSION, generation, active.as_ref())),
            None => Err(invalid("initialize requires a string protocolVersion")),
        },
        "ping" | "tools/list" if !params.is_object() => Err(invalid("params must be an object")),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(schema::tools(&StartupCapabilities {
            indexed: active.is_some(), targeted: bound.is_some(), writable: overlay.writable(),
            live: live.is_some() || gba_rom.is_some() || gdb_extra.is_some(), live_linux: live.is_some(),
        })),
        "tools/call" => call(params, active, bound, project, overlay, trace, live, gba_rom, gdb_extra, sessions, revisions, cap),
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

fn option_field(key: &str) -> bool {
    !matches!(key, "target" | "selector" | "revision_id" | "ir" | "query" | "kind" | "site" | "value" | "observation"
        | "direction" | "seed" | "include_contracts" | "options")
}

// Keep subjects/selectors outside options. The original deny_unknown_fields
// deserializers still validate every option and enforce the same sandbox caps.
fn normalize_options(options: Options, arguments: &mut Value) -> Result<(), InvalidParams> {
    let Some(args) = arguments.as_object_mut() else { return Ok(()); };
    if options == Options::Comparison {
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
            if options.insert(key.clone(), value).is_some() {
                return Err(invalid(format!("duplicate comparison option {key:?}")));
            }
        }
        args.insert("options".into(), Value::Object(options));
    } else if options == Options::Grouped && let Some(options) = args.remove("options") {
        let Value::Object(fields) = options else { return Err(invalid("options must be an object")); };
        for (key, value) in fields {
            if !option_field(&key) {
                return Err(invalid(format!("invalid grouped option {key:?}")));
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
    live: Option<crate::runtime::LiveImage<'a>>,
    gba_rom: Option<crate::runtime::GbaLiveImage<'a>>,
    gdb_extra: Option<crate::runtime::GdbExtraImage<'a>>,
    sessions: &'a mut crate::runtime::session::SessionManager,
    revisions: &'a mut patch::RevisionStore,
    cap: usize,
    out: Bounded,
    content_truncated: bool,
    query_error: bool,
    index_metadata: bool,
    patch_meta: Option<Value>,
}

#[allow(clippy::too_many_arguments)]
fn call(params: Value, active: &mut Option<Active<'_>>, bound: Option<&BoundImage<'_, '_>>,
    project: Option<&Project>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, live: Option<crate::runtime::LiveImage<'_>>,
    gba_rom: Option<crate::runtime::GbaLiveImage<'_>>, gdb_extra: Option<crate::runtime::GdbExtraImage<'_>>,
    sessions: &mut crate::runtime::session::SessionManager,
    revisions: &mut patch::RevisionStore, cap: usize,
) -> Result<Value, InvalidParams> {
    let ToolCall { name, mut arguments, .. } = parse(params)?;
    let spec = registry::specs().iter().find(|spec| spec.name == name);
    normalize_options(spec.map_or(Options::Flat, |spec| spec.options), &mut arguments)?;
    let index_metadata = spec.is_none_or(|spec| spec.metadata != Metadata::None);
    let include_contracts = index_metadata && arguments.as_object_mut()
        .and_then(|args| args.remove("include_contracts"))
        .map(|value| value.as_bool().ok_or_else(|| invalid("include_contracts must be a boolean")))
        .transpose()?.unwrap_or(false);
    let spec = spec.ok_or_else(|| invalid("unknown tool"))?;
    let mut context = ToolContext { spec, active, bound, project, overlay, trace, live, gba_rom, gdb_extra, sessions, revisions, cap, out: Bounded::new(cap),
        content_truncated: false, query_error: false, index_metadata, patch_meta: None };
    let result = spec.invoke(arguments, &mut context)?;
    let ToolContext { active, mut out, content_truncated, query_error, index_metadata, patch_meta, .. } = context;
    let is_error = query_error || result.is_err();
    if let Err(message) = result {
        out = Bounded::new(cap);
        out.extend(message.as_bytes());
    }
    let metadata = active.as_ref().filter(|_| index_metadata).map(|active|
        active.metadata(include_contracts || spec.metadata == Metadata::Full));
    let output = out.text();
    let text = serde_json::to_string(&ToolOutput {
        metadata, patch: patch_meta, output, truncated: (!is_error && content_truncated) || output.len() < out.original_bytes, original_bytes: out.original_bytes,
    }).map_err(|_| (-32603, "Could not encode tool result".into()))?;
    Ok(json!({"isError": is_error, "content": [{"type": "text", "text": text}]}))
}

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
