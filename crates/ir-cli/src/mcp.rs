//! Newline-delimited MCP stdio transport for an already built index.
use std::{fs, io::{self, BufRead, Write}};

use ir_index::{Header, WorkspaceSession};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::eval;
use crate::image_bytes::{self, Image, Options as ImageOptions};

mod overlay;

pub(super) const USAGE: &str = "\
Usage: custom-ir mcp [--index PATH [--cache PATH]] [(--pe|--elf|--real|--n64) PATH] [--max-output-bytes N]
                     [--overlay PATH [--writable-overlay]]

Serve one active, read-only index across MCP calls. Without --index, use
open_index first. An explicit QIDX cache must match the source index.
read_image_bytes reads only the guest image loaded at startup, if supplied.
eval_function, eval_call_sites and decompile_pseudo use that same startup-bound
image. Call-site evaluation also requires a matching active index.
Overlay tools write only with --overlay PATH and --writable-overlay at startup.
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
    let mut overlay_path = None;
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
            "--overlay" => &mut overlay_path,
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
    let mut active = index.as_deref().map(|path| Active::open(path, cache.as_deref())).transpose()?;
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
            respond(&line, &mut active, image.as_ref(), &mut overlay, cap)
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

fn respond(line: &[u8], active: &mut Option<Active>, image: Option<&Image>, overlay: &mut overlay::State, cap: usize) -> Option<Value> {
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
        "tools/call" => call(params, active, image, overlay, cap),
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
        tool("query_function", "Report a function's recorded signature, effects, accesses, returns and shapes.",
            json!({"selector": string, "format": format}), &["selector"]),
        tool("query_index", "Run a read-only index query; --call-paths takes FROM and TO separated by a newline.",
            json!({"option": {"type": "string", "enum": QUERY_OPTIONS}, "arg": string, "format": format}), &["option"]),
        tool("index_scorecard", "Report deterministic index evaluation metrics as JSON.", json!({}), &[]),
        tool("query_call_sites", "Report paired arguments at known direct call sites of an indexed target.",
            json!({"target": string}), &["target"]),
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
        tool("eval_call_sites", "Evaluate paired direct call-site inputs from the active index in its matching startup-bound image.",
            json!({"target": string, "force": boolean, "max_steps": count(eval::MAX_STEPS),
                "max_total_steps": count(eval::MAX_TOTAL_STEPS), "max_sites": count(eval::MAX_SITES),
                "assume_default_mxcsr": boolean, "include_initial_data": boolean}), &["target"]),
        tool("decompile_pseudo", "Render a function from the startup-bound guest image and active index/overlay.",
            json!({"target": string, "strict": boolean, "verbose": boolean}), &["target"]),
    ];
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
struct Function { selector: String, #[serde(default)] format: Format }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CallSites { target: String }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Decompile {
    target: String,
    #[serde(default)]
    strict: bool,
    #[serde(default)]
    verbose: bool,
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

fn call(params: Value, active: &mut Option<Active>, image: Option<&Image>, overlay: &mut overlay::State, cap: usize) -> Result<Value, InvalidParams> {
    let ToolCall { name, arguments, .. } = parse(params)?;
    let mut out = Bounded::new(cap);
    let mut query = |option: &str, arg: Option<&str>, format: Format| {
        with_active(active, |active| active.session.query_with_overlay(option, arg, &mut out, format == Format::Json, overlay.value.as_ref()))
    };
    let result = match name.as_str() {
        "open_index" => {
            let Open { index_path, cache_path } = parse(arguments)?;
            Active::open(&index_path, cache_path.as_deref()).and_then(|next| {
                overlay.check_index(&next.session)?;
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
            query("--function", Some(&selector), format)
        }
        "query_call_sites" => {
            let CallSites { target } = parse(arguments)?;
            if target.trim().is_empty() { return Err(invalid("target must not be empty")); }
            query("--call-sites", Some(&target), Format::Json)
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
        "eval_call_sites" => {
            let request: eval::BatchOptions = parse(arguments)?;
            request.validate().map_err(invalid)?;
            image.ok_or_else(|| "no guest image was bound at MCP startup".into())
                .and_then(|image| with_active(active, |active| {
                    let result = eval::batch(image, &mut active.session, &request)?;
                    eval::write_json(&mut out, &result)
                }))
        }
        "decompile_pseudo" => {
            let Decompile { target, strict, verbose } = parse(arguments)?;
            if target.trim().is_empty() || target.len() > 1024 || !target.chars().all(image_bytes::printable) {
                return Err(invalid("expected a printable nonempty function selector up to 1024 bytes"));
            }
            image.ok_or_else(|| "no guest image was bound at MCP startup".into()).and_then(|image| {
                let mut options = crate::inspect::bound::Options { target, strict, verbose, index: None, overlay: overlay.value.as_ref() };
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
