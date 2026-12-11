//! Newline-delimited MCP stdio transport for an already built index.
use std::{fs, io::{self, BufRead, Write}};
use std::path::Path;

use ir_index::{Header, WorkspaceSession};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::check::{BoundImage, BoundOptions};
use crate::eval;
use crate::image_bytes::{self, Image, Options as ImageOptions};

mod overlay;

pub(super) const USAGE: &str = "\
Usage: custom-ir mcp [--index PATH [--cache PATH]] [(--pe|--elf|--real|--n64) PATH] [--max-output-bytes N]
                     [--project PATH] [--overlay PATH [--writable-overlay]] [--trace FILE]

Serve one active, read-only index across MCP calls. Without --index, use
open_index first. An explicit QIDX cache must match the source index.
read_image_bytes reads only the guest image loaded at startup, if supplied.
eval_function, eval_call_sites, decompile_pseudo, export_ir and check_* use that
same startup-bound image. Call-site evaluation also requires a matching active index.
--project binds exact check receipts to a matched cartridge ELF and ROM at startup.
Overlay tools write only with --overlay PATH and --writable-overlay at startup.
Trace and snapshot reads use only --trace FILE from startup, bound to the guest image and index.
Stdio uses one JSON-RPC object per line, not Content-Length framing. Encode
newlines inside strings as JSON escapes. Blank lines are ignored; lines over
1 MiB are rejected and drained before the next request.
--max-output-bytes caps unescaped tool output (default 65536, max 4194304).
Metadata and the JSON-RPC envelope are not included in this cap. Tool text is
JSON with metadata, output, truncated, and original_bytes fields.";

const MAX_LINE: usize = 1 << 20;
const MAX_OUTPUT: usize = 4 << 20;
const DEFAULT_OUTPUT: usize = 64 << 10;
const PROTOCOL_VERSION: &str = "2025-11-25";
const QUERY_OPTIONS: &[&str] = &[
    "--callers", "--callees", "--indirect-sites", "--indirect-tables", "--who-touches",
    "--global-struct", "--top-globals", "--address", "--symbol", "--call-paths",
    "--unknown-causes", "--explain-unknown", "--transitive-effects", "--failures",
    "--xrefs", "--refs-from", "--call-sites",
];

pub(super) fn run(args: Vec<String>, mut input: impl BufRead, mut out: impl Write) -> Result<(), String> {
    let (mut index, mut cache, mut cap) = (None, None, None);
    let mut project = None;
    let mut overlay_path = None;
    let mut trace_path = None;
    let mut writable_overlay = false;
    let mut image = ImageOptions::default();
    let mut args = args.into_iter();
    while let Some(flag) = args.next() {
        if image.take(&flag, &mut args)? { continue; }
        if flag == "--writable-overlay" {
            if std::mem::replace(&mut writable_overlay, true) { return Err("repeated --writable-overlay".into()); }
            continue;
        }
        let slot = match flag.as_str() {
            "--index" => &mut index,
            "--cache" => &mut cache,
            "--trace" => &mut trace_path,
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
    let image = image.load()?;
    let elf = image.as_ref().map(eval::cartridge_elf).transpose()?.flatten();
    let cartridge = match (image.as_ref(), elf.as_ref()) {
        (Some(Image::Real { bytes, .. }), Some(elf)) => Some(gba_image::ExecutableRom::new(elf, bytes)?),
        _ => None,
    };
    let project = project.as_deref().map(Path::new);
    let receipts = if let Some(path) = project {
        let (Some(Image::Real { bytes, .. }), Some(cartridge)) = (image.as_ref(), cartridge.as_ref()) else {
            return Err("--project requires a startup --real directory with a matched ELF and ROM".into());
        };
        Some(crate::check::load_summaries(path, cartridge, bytes, false)?)
    } else { None };
    let readonly = receipts.as_ref().map(|view| ir_passes::ReadOnlyImage::new(view.ranges.as_ref())).transpose()?;
    let validated = match (&receipts, &readonly, image.as_ref()) {
        (Some(view), Some(readonly), Some(Image::Real { bytes, .. })) =>
            Some(ir_analysis::view::ValidatedSummaries::new(&view.bound, readonly, bytes)?),
        _ => None,
    };
    let bound = image.as_ref().map(|image| BoundImage {
        image, cartridge: cartridge.as_ref(), receipts: validated.as_ref(), project,
    });
    let mut active = index.as_deref().map(|path| Active::open(path, cache.as_deref())).transpose()?;
    let trace = trace_path.as_deref().map(|path| crate::trace_audit::load_bound(path, image.as_ref(),
        active.as_ref().map(|a| a.session.header()))).transpose()?;
    let classes = image.as_ref().filter(|_| trace.is_some()).map(crate::inspect::executable::bound_trace_classes).transpose()?;
    let trace = trace.as_ref().zip(classes.as_ref()).map(|(trace, classes)| ir_report::pseudo::TracePresentation { trace, classes });
    let mut overlay = overlay::State::open(overlay_path.map(Into::into), writable_overlay, image.as_ref(),
        active.as_ref().map(|active| &active.session))?;
    let mut line = Vec::new();
    loop {
        line.clear();
        // Read at most one byte past the cap; discard the rest without buffering.
        let read = std::io::Read::take(&mut input, (MAX_LINE + 1) as u64)
            .read_until(b'\n', &mut line).map_err(|e| e.to_string())?;
        if read == 0 { return Ok(()); }
        let response = if read > MAX_LINE && !line.ends_with(b"\n") {
            input.skip_until(b'\n').map_err(|e| e.to_string())?;
            Some(rpc_error(Value::Null, -32700, "Request line exceeds 1 MiB"))
        } else if line.iter().all(u8::is_ascii_whitespace) {
            None
        } else {
            respond(&line, &mut active, bound.as_ref(), &mut overlay, trace, cap)
        };
        if let Some(response) = response {
            serde_json::to_writer(&mut out, &response).map_err(|e| e.to_string())?;
            out.write_all(b"\n").and_then(|()| out.flush()).map_err(|e| e.to_string())?;
        }
    }
}

struct Active {
    session: WorkspaceSession,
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
        Ok(Self { session, scorecard: None, callees: None })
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

fn respond(line: &[u8], active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, cap: usize,
) -> Option<Value> {
    let mut request: Value = match serde_json::from_slice(line) {
        Ok(request) => request,
        Err(_) => return Some(rpc_error(Value::Null, -32700, "Parse error")),
    };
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
    let params = fields.remove("params").unwrap_or_else(|| json!({}));
    let result = match method.as_str() {
        "initialize" => match params.get("protocolVersion").and_then(Value::as_str) {
            Some(version @ ("2024-11-05" | "2025-06-18" | PROTOCOL_VERSION)) => Ok(initialized(version)),
            Some(_) => Ok(initialized(PROTOCOL_VERSION)),
            None => Err(invalid("initialize requires a string protocolVersion")),
        },
        "ping" | "tools/list" if !params.is_object() => Err(invalid("params must be an object")),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(tools(overlay.writable())),
        "tools/call" => call(params, active, bound, overlay, trace, cap),
        _ => Err((-32601, "Method not found".into())),
    };
    Some(match result {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err((code, message)) => rpc_error(id, code, &message),
    })
}

fn initialized(version: &str) -> Value {
    json!({ "protocolVersion": version, "capabilities": {"tools": {}},
        "serverInfo": {"name": "custom-ir", "version": env!("CARGO_PKG_VERSION")} })
}

fn tool(name: &str, description: &str, properties: Value, required: &[&str]) -> Value {
    json!({"name": name, "description": description, "inputSchema": {
        "type": "object", "properties": properties, "required": required, "additionalProperties": false
    }})
}

fn function_tool(name: &str, description: &str, primary: &str, properties: Value, required: &[&str]) -> Value {
    let alias = if primary == "target" { "selector" } else { "target" };
    let mut definition = tool(name, &format!("{description} Supply either {primary} or {alias}, not both."),
        properties, required);
    let schema = &mut definition["inputSchema"];
    // Unicode White_Space, matching Rust's trim; ECMAScript \s has a different set.
    let non_blank = r"[^\u0009-\u000D\u0020\u0085\u00A0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]";
    schema["properties"][primary] = json!({"type": "string", "pattern": non_blank, "description": "Function selector."});
    schema["properties"][alias] = json!({"type": "string", "pattern": non_blank, "description": format!("Alias for {primary}.")});
    schema["oneOf"] = json!([{"required": [primary]}, {"required": [alias]}]);
    definition
}

fn tools(writable: bool) -> Value {
    let string = json!({"type": "string"});
    let format = json!({"type": "string", "enum": ["text", "json"]});
    let boolean = json!({"type": "boolean"});
    let count = |max| json!({"type": "integer", "minimum": 1, "maximum": max});
    let literal = json!({"anyOf": [string, {"type": "integer", "minimum": 0}]});
    let mut tools = vec![
        tool("open_index", "Open or replace the active index, optionally with a validated QIDX cache.",
            json!({"index_path": string, "cache_path": string}), &["index_path"]),
        tool("index_stats", "Report index statistics.", json!({}), &[]),
        tool("find_symbols", "Search raw and demangled function names and object names.",
            json!({"pattern": string, "json": {"type": "boolean"}}), &["pattern"]),
        function_tool("query_function", "Report a function's recorded signature, effects, accesses, returns and shapes.",
            "selector", json!({"format": format}), &[]),
        tool("query_index", "Run a read-only index query; --call-paths takes FROM and TO separated by a newline.",
            json!({"option": {"type": "string", "enum": QUERY_OPTIONS}, "arg": string, "format": format}), &["option"]),
        tool("index_scorecard", "Report deterministic index evaluation metrics as JSON.", json!({}), &[]),
        function_tool("query_call_sites", "Report paired arguments at known direct call sites of an indexed target.",
            "target", json!({}), &[]),
        tool("read_image_bytes", "Read initial bytes from the guest image bound at startup; never reads a request-supplied path.",
            json!({"address": {"anyOf": [string, {"type": "integer", "minimum": 0}]},
                "length": {"type": "integer", "minimum": 1, "maximum": image_bytes::MAX_LENGTH}}), &["address", "length"]),
        tool("eval_function", "Evaluate a function in the guest image bound at startup.",
            json!({"entry": literal, "regs": {"type": "object", "additionalProperties": literal},
                "buffers": {"type": "object", "maxProperties": eval::MAX_BUFFERS, "additionalProperties": {
                    "anyOf": [count(eval::MAX_BUFFER), {"type": "string", "maxLength": eval::MAX_BUFFER * 2}]}},
                "max_steps": count(eval::MAX_STEPS), "assume_default_mxcsr": boolean, "stop_at": literal,
                "inspect_mem": {"type": "array", "items": string, "maxItems": eval::MAX_INSPECTIONS},
                "smt_concretize": string, "include_initial_data": boolean}), &["entry"]),
        tool("eval_snapshot", "Evaluate a captured invocation by ID from the trace bound at startup.",
            json!({"snapshot_id": string, "regs": {"type": "object", "additionalProperties": literal},
                "max_steps": count(eval::MAX_STEPS), "stop_at": literal,
                "inspect_mem": {"type": "array", "items": string, "maxItems": eval::MAX_INSPECTIONS}}), &["snapshot_id"]),
        function_tool("eval_call_sites", "Evaluate paired direct call-site inputs from the active index in its matching startup-bound image.",
            "target", json!({"force": boolean, "max_steps": count(eval::MAX_STEPS),
                "max_total_steps": count(eval::MAX_TOTAL_STEPS), "max_sites": count(eval::MAX_SITES),
                "assume_default_mxcsr": boolean, "include_initial_data": boolean}), &[]),
        function_tool("decompile_pseudo", "Render a function from the startup-bound guest image and active index/overlay.",
            "target", json!({"strict": boolean, "verbose": boolean, "smt_prune": boolean}), &[]),
        function_tool("export_ir", "Export structured L1 JSON from the startup-bound guest image and optional matching index.",
            "target", json!({}), &[]),
    ];
    let limits = ir_sat::path::Limits::default();
    for (name, description) in [
        ("check_reach", "Check reachability: query is bbN, return, or 0xPC."),
        ("check_bounds", "Check bounds and known bits: query is BLOCK:OPERAND."),
        ("check_assert", "Prove or refute a bit-vector formula: query is BLOCK:FORMULA."),
        ("check_depends_on", "Check dependence: query is BLOCK:OPERAND:INPUT."),
    ] {
        tools.push(function_tool(name, description, "target", json!({
            "query": string, "block": string,
            "max_steps": count(MAX_CHECK_STEPS),
            "max_blocks": count(limits.max_blocks), "max_ops": count(limits.max_ops),
            "max_gates": count(limits.max_gates), "max_calls": count(limits.max_calls),
            "max_ticks": {"type": "integer", "minimum": 1, "maximum": limits.max_ticks},
            "max_table_bytes": count(limits.max_table_cells),
            "inline_depth": {"type": "integer", "minimum": 0, "maximum": MAX_INLINE_DEPTH},
            "private_stack": boolean, "ram": boolean,
            "assume_aligned_loads": boolean, "assume_default_mxcsr": boolean,
        }), &["query"]));
    }
    if writable { tools.extend(overlay::tools()); }
    json!({"tools": tools})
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
struct Open {
    index_path: String,
    #[serde(default, deserialize_with = "present_string")]
    cache_path: Option<String>,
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
struct CallSites {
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

const MAX_INLINE_DEPTH: usize = 2;
const MAX_CHECK_STEPS: usize = 8192;

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Check {
    #[serde(default, alias = "selector", deserialize_with = "present_string")]
    target: Option<String>,
    query: String,
    #[serde(default, deserialize_with = "present_string")]
    block: Option<String>,
    max_steps: usize,
    max_blocks: usize,
    max_ops: usize,
    max_gates: usize,
    max_calls: usize,
    max_ticks: u64,
    max_table_bytes: usize,
    inline_depth: usize,
    private_stack: bool,
    ram: bool,
    assume_aligned_loads: bool,
    assume_default_mxcsr: bool,
}

impl Default for Check {
    fn default() -> Self {
        let limits = ir_sat::path::Limits::default();
        Self { target: None, query: String::new(), block: None, max_steps: MAX_CHECK_STEPS, max_blocks: limits.max_blocks,
            max_ops: limits.max_ops, max_gates: limits.max_gates, max_calls: limits.max_calls, max_ticks: limits.max_ticks,
            max_table_bytes: limits.max_table_cells, inline_depth: 0, private_stack: false, ram: false,
            assume_aligned_loads: false, assume_default_mxcsr: false }
    }
}

impl Check {
    fn options(&self) -> Result<BoundOptions, InvalidParams> {
        let caps = Self::default();
        for (name, requested, cap) in [
            ("max_steps", self.max_steps, caps.max_steps),
            ("max_blocks", self.max_blocks, caps.max_blocks), ("max_ops", self.max_ops, caps.max_ops),
            ("max_gates", self.max_gates, caps.max_gates), ("max_calls", self.max_calls, caps.max_calls),
            ("max_table_bytes", self.max_table_bytes, caps.max_table_bytes),
        ] {
            if !(1..=cap).contains(&requested) { return Err(invalid(format!("{name} must be in 1..={cap}"))); }
        }
        if !(1..=caps.max_ticks).contains(&self.max_ticks) {
            return Err(invalid(format!("max_ticks must be in 1..={}", caps.max_ticks)));
        }
        if self.inline_depth > MAX_INLINE_DEPTH { return Err(invalid(format!("inline_depth must be at most {MAX_INLINE_DEPTH}"))); }
        Ok(BoundOptions {
            limits: ir_sat::path::Limits { max_blocks: self.max_blocks, max_ops: self.max_ops, max_gates: self.max_gates,
                max_calls: self.max_calls, max_ticks: self.max_ticks, max_table_cells: self.max_table_bytes },
            replay_steps: self.max_steps,
            inline_depth: self.inline_depth, private_stack: self.private_stack, ordinary_ram: self.ram,
            aligned: self.assume_aligned_loads, mxcsr: self.assume_default_mxcsr,
        })
    }
}

fn selector(target: &str) -> Result<(), InvalidParams> {
    if target.trim().is_empty() || target.len() > 1024 || !target.chars().all(image_bytes::printable) {
        return Err(invalid("expected a printable nonempty selector up to 1024 bytes"));
    }
    Ok(())
}

fn function_target(target: Option<String>) -> Result<String, InvalidParams> {
    target.filter(|value| !value.trim().is_empty()).ok_or_else(|| invalid("expected exactly one nonempty target or selector"))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadImageBytes { address: ImageAddress, length: usize }

#[derive(Deserialize)]
#[serde(untagged)]
enum ImageAddress { Number(u64), Hex(String) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    option: String,
    #[serde(default, deserialize_with = "present_string")]
    arg: Option<String>,
    #[serde(default)]
    format: Format,
}

fn present_string<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<String>, D::Error> {
    String::deserialize(deserializer).map(Some)
}

#[derive(Deserialize, Default, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Format { #[default] Text, Json }

fn parse<T: DeserializeOwned>(value: Value) -> Result<T, InvalidParams> {
    if !value.is_object() { return Err(invalid("expected an object")); }
    serde_json::from_value(value).map_err(|e| invalid(e.to_string()))
}

fn call(params: Value, active: &mut Option<Active>, bound: Option<&BoundImage<'_, '_>>, overlay: &mut overlay::State,
    trace: Option<ir_report::pseudo::TracePresentation<'_>>, cap: usize,
) -> Result<Value, InvalidParams> {
    let image = bound.map(|bound| bound.image);
    let ToolCall { name, arguments, .. } = parse(params)?;
    let mut out = Bounded::new(cap);
    let mut query = |option: &str, arg: Option<&str>, format: Format| {
        with_active(active, |active| active.session.query_with_trace(option, arg, &mut out, format == Format::Json,
            overlay.value.as_ref(), trace.map(|t| t.trace)))
    };
    let result = match name.as_str() {
        "open_index" => {
            let Open { index_path, cache_path } = parse(arguments)?;
            Active::open(&index_path, cache_path.as_deref()).and_then(|next| {
                overlay.check_index(&next.session)?;
                if let Some(trace) = trace {
                    trace.trace.check_image(&next.session.header().sha1)?;
                    image.ok_or("no startup-bound guest image")?.check_index(next.session.header())?;
                }
                *active = Some(next);
                Ok(())
            })
        }
        "index_stats" | "index_scorecard" if arguments.as_object().is_none_or(|a| !a.is_empty()) =>
            return Err(invalid("tool takes no arguments")),
        "index_stats" => query("--stats", None, Format::Text),
        "find_symbols" => {
            let Find { pattern, json } = parse(arguments)?;
            query("--find", Some(&pattern), if json { Format::Json } else { Format::Text })
        }
        "query_function" => {
            let Function { selector, format } = parse(arguments)?;
            query("--function", Some(&function_target(selector)?), format)
        }
        "query_call_sites" => {
            let CallSites { target } = parse(arguments)?;
            query("--call-sites", Some(&function_target(target)?), Format::Json)
        }
        "read_image_bytes" => {
            let ReadImageBytes { address, length } = parse(arguments)?;
            let address = match address {
                ImageAddress::Number(address) => address,
                ImageAddress::Hex(text) => image_bytes::parse_address(&text).ok_or_else(|| invalid("invalid guest address"))?,
            };
            image_bytes::check_length(length).map_err(invalid)?;
            if let Some(image) = image {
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
            let request: Check = parse(arguments)?;
            selector(&request.query)?;
            let settings = request.options()?;
            let target = function_target(request.target)?;
            selector(&target)?;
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
            bound.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|bound|
                bound.check(&mut out, &target, flag, query, settings).map(|_| ()))
        }
        "decompile_pseudo" | "export_ir" => {
            let (target, format, strict, verbose, smt_prune) = if name == "export_ir" {
                let CallSites { target } = parse(arguments)?;
                (target, crate::format::Format::IrJson, false, false, false)
            } else {
                let Decompile { target, strict, verbose, smt_prune } = parse(arguments)?;
                if strict && smt_prune { return Err(invalid("smt_prune cannot be combined with strict")); }
                (target, crate::format::Format::Pseudo, strict, verbose, smt_prune)
            };
            let target = function_target(target)?;
            selector(&target)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|image| {
                let mut options = crate::inspect::bound::Options {
                    target, format, strict, verbose, smt_prune, index: None, overlay: overlay.value.as_ref(), trace,
                };
                let mut session = None;
                if let Some(active) = active {
                    image.check_index(active.session.header())?;
                    if active.callees.is_none() {
                        let snapshot = active.session.report_snapshot()?;
                        let header = &snapshot.header;
                        active.callees = Some(ir_report::brief::CalleeIndex::from_snapshot(
                            snapshot, image.digest(), &header.isa, &header.abi)?);
                    }
                    options.index = active.callees.as_ref();
                    session = Some(&mut active.session);
                }
                crate::inspect::bound::render(&mut out, image, session, options)
            })
        }
        "annotate_symbol" | "define_struct" | "add_site_note" => {
            overlay.write(&name, arguments, active.as_mut().map(|active| &mut active.session), image)?;
            writeln!(out, "overlay updated").map_err(|e| e.to_string())
        }
        "query_index" => {
            let Query { option, arg, format } = parse(arguments)?;
            if !QUERY_OPTIONS.contains(&option.as_str()) {
                return Err(invalid("query option is not allowlisted"));
            }
            if format == Format::Json && !matches!(option.as_str(), "--address" | "--symbol" | "--explain-unknown"
                | "--xrefs" | "--refs-from" | "--call-sites" | "--global-struct") {
                return Err(invalid("query option does not support JSON"));
            }
            query(&option, arg.as_deref(), format)
        }
        "index_scorecard" => with_active(active, |active| active.write_scorecard(&mut out)),
        _ => return Err(invalid("unknown tool")),
    };
    let is_error = result.is_err();
    if let Err(message) = result {
        out = Bounded::new(cap);
        out.extend(message.as_bytes());
    }
    let metadata = (name != "read_image_bytes").then(|| active.as_ref().map(|active| active.session.header())).flatten();
    let output = out.text();
    let text = serde_json::to_string(&ToolOutput {
        metadata, output, truncated: output.len() < out.original_bytes, original_bytes: out.original_bytes,
    }).map_err(|_| (-32603, "Could not encode tool result".into()))?;
    Ok(json!({"isError": is_error, "content": [{"type": "text", "text": text}]}))
}

fn with_active(active: &mut Option<Active>, f: impl FnOnce(&mut Active) -> Result<(), String>) -> Result<(), String> {
    f(active.as_mut().ok_or("no active index; use open_index first")?)
}

#[derive(Serialize)]
struct ToolOutput<'a> {
    metadata: Option<&'a Header>,
    output: &'a str,
    truncated: bool,
    original_bytes: usize,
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
