//! MCP input schemas and shared option/metadata decoration.
use serde_json::{Value, json};
use crate::{audit, challenge, eval, image_bytes::{self, SELECTOR_BYTES}, inspect::slice_view, learn, standalone};
use crate::check::{DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH};
use crate::{check::CheckKind, runtime::{MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_CHASE_DEPTH, MAX_EVENTS, MAX_PROBES, MAX_SPANS, MAX_STACK_BYTES, MAX_STEPS, MAX_TIMEOUT_MS}};
use super::{option_field, registry::{self, Metadata, Options, StartupCapabilities}};
use super::query::{MAX_HOPS, MAX_LANDMARKS, QUERY_OPTIONS};

fn tool(name: &str, description: &str, properties: Value, required: &[&str]) -> Value {
    json!({"name": name, "description": description, "inputSchema": {
        "type": "object", "properties": properties, "required": required, "additionalProperties": false
    }})
}

// Unicode White_Space, matching Rust's trim; ECMAScript \s has a different set.
const NON_BLANK: &str = r"[^\u0009-\u000D\u0020\u0085\u00A0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]";

fn function_tool(name: &str, description: &str, primary: &str, properties: Value, required: &[&str]) -> Value {
    let alias = if primary == "target" { "selector" } else { "target" };
    let mut definition = tool(name, &format!("{description} Supply either {primary} or {alias}, not both."),
        properties, required);
    let schema = &mut definition["inputSchema"];
    schema["properties"][primary] = json!({"type": "string", "pattern": NON_BLANK,
        "description": format!("Printable function selector, at most {SELECTOR_BYTES} UTF-8 bytes.")});
    schema["properties"][alias] = schema["properties"][primary].clone();
    schema["oneOf"] = json!([{"required": [primary]}, {"required": [alias]}]);
    definition
}

fn inspection_tool(name: &str, description: &str, mut properties: Value, required: &[&str], has_view: bool) -> Value {
    properties["max_functions"] = json!({"type":"integer","minimum":1,
        "maximum":ir_analysis::discover::Limits::default().max_functions});
    properties["root_only"] = json!({"type":"boolean","default":true});
    properties["assume_default_mxcsr"] = json!({"type":"boolean"});
    properties["assume_aligned_loads"] = json!({"type":"boolean",
        "description":"Assume natural load alignment (GBA and N64 only)."});
    if has_view {
        properties["view"] = json!({"type":"string","enum":["canonical","guided","clean"],
            "description":"Defaults to canonical unless mem2reg selects clean."});
        properties["mem2reg"] = json!({"type":"boolean",
            "description":"Promote private stack locals; implies clean and excludes strict."});
    }
    function_tool(name, description, "target", properties, required)
}

pub(super) fn tools(startup: &StartupCapabilities) -> Value {
    let tools = registry::specs().iter().filter(|spec| spec.visible(startup)).map(|spec| {
        let mut tool = (spec.schema)();
        decorate(&mut tool, spec.options, spec.metadata);
        tool
    }).collect();
    Value::Object([("tools".into(), Value::Array(tools))].into_iter().collect())
}

fn decorate(tool: &mut Value, options: Options, metadata: Metadata) {
    if options == Options::Comparison {
        let props = &mut tool["inputSchema"]["properties"];
        let options = props["options"]["properties"].as_object().expect("comparison options").clone();
        props.as_object_mut().expect("properties").extend(options);
    } else if options == Options::Grouped {
        let props = &mut tool["inputSchema"]["properties"];
        let mut options = props.as_object().expect("properties").clone();
        options.retain(|key, _| option_field(key));
        props["options"] = json!({"type":"object","additionalProperties":false,"properties":options,
            "description":"Pass options here or at top level; do not repeat a field."});
    }
    if let Some(options) = tool["inputSchema"]["properties"]["options"]["properties"].as_object() {
        let uses_caller_ranges = options.contains_key("use_caller_ranges");
        let exclusions: Vec<_> = options.keys().filter(|key| tool["inputSchema"]["properties"].get(*key).is_some())
            .map(|key| json!({"not":{"required":["options",key],"properties":{"options":{"required":[key]}}}})).collect();
        if !exclusions.is_empty() { tool["inputSchema"]["allOf"] = Value::Array(exclusions); }
        if uses_caller_ranges {
            tool["inputSchema"]["allOf"].as_array_mut().expect("grouped check options").push(json!({
                "if":{"required":["ir"]},
                "then":{"properties":{"use_caller_ranges":{"const":false},
                    "options":{"properties":{"use_caller_ranges":{"const":false}}}}}
            }));
        }
    }
    if metadata != Metadata::None {
        tool["inputSchema"]["properties"]["include_contracts"] = json!({"type": "boolean",
            "description": "Include the full contract prose when index metadata applies."});
    }
}

fn string() -> Value { json!({"type": "string"}) }

fn text_format() -> Value { json!({"type": "string", "enum": ["text", "json"]}) }

fn boolean() -> Value { json!({"type": "boolean"}) }

fn count(max: impl serde::Serialize) -> Value { json!({"type": "integer", "minimum": 1, "maximum": max}) }

fn literal() -> Value { json!({"anyOf": [string(), {"type": "integer", "minimum": 0}]}) }

fn entry() -> Value {
    let mut schema = literal();
    schema["description"] = json!("Function symbol name or guest entry address (integer or hexadecimal string).");
    schema
}

fn memory() -> Value {
    json!({"type":"array","maxItems":eval::MAX_MEMORY_REGIONS,"uniqueItems":true,
        "items":{"type":"string","pattern":"^(?:0[xX])?[0-9a-fA-F]+=(?:[0-9a-fA-F]{2})+$"},
        "description":"Writable ADDR=HEX regions as in --mem. Hexadecimal guest addresses and nonempty byte pairs only; \
            1 MiB total. No paths, gaps in an address span, overlaps, or shadowing executable code or existing mappings."})
}

fn regs() -> Value {
    json!({"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": literal()})
}

fn buffers() -> Value {
    json!({"type": "object", "maxProperties": eval::MAX_BUFFERS, "additionalProperties": {
        "anyOf": [count(eval::MAX_BUFFER), {"type": "string", "maxLength": eval::MAX_BUFFER * 2}]}})
}

fn inspections() -> Value { json!({"type": "array", "items": string(), "maxItems": eval::MAX_INSPECTIONS}) }

fn ir_format() -> Value { json!({"type": "string", "enum": ["ir", "pseudo", "ir-json"]}) }

fn inline_ir() -> Value {
    json!({"type": "string", "minLength": 1, "maxLength": standalone::MAX_INLINE_IR_BYTES,
        "description": "Verified L1 IR text, at most 262144 UTF-8 bytes."})
}

fn witness_limit() -> Value {
    json!({"type": "integer", "minimum": 0, "description": "Cap witnesses; 0 suppresses examples."})
}

fn all_witnesses() -> Value {
    json!({"type": "boolean", "description": "Show all witnesses; incompatible with witness_limit when true."})
}

fn subject() -> Value { json!({"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK}) }

pub(super) fn compare_functions(name: &str) -> Value {
    let mut comparison_ir = inline_ir();
    comparison_ir["description"] = json!(format!(
        "Verified inline L1 IR, at most {} UTF-8 bytes, {} blocks and {} instructions per function; \
         at most {} bits per value and {} lanes per lane_map result.",
        standalone::MAX_INLINE_IR_BYTES, crate::compare::MAX_INLINE_BLOCKS, crate::compare::MAX_INLINE_INSTS,
        standalone::MAX_INLINE_WIDTH, standalone::MAX_INLINE_LANES));
    tool(name, "Compare two inline L1 functions. Independent check query or cumulative return/events/ram observations; no paths.",
        json!({"left_ir":comparison_ir,"right_ir":comparison_ir,"options":{"type":"object","additionalProperties":false,"properties":{
            "format":text_format(),"observe":{"enum":["return","events","ram"]},
            "registers":{"type":"array","items":string(),"maxItems":64},
            "zero_extend":{"type":"array","items":string(),"maxItems":64,"description":"regN:bits entry zero-extension premises"},
            "private_stack":{"type":"string","description":"regN:frame_bytes:alignment"},
            "axioms":string(),"left_axioms":string(),"right_axioms":string(),
            "left_table":{"type":"string","description":"hex_address:hex_bytes"},
            "right_table":{"type":"string","description":"hex_address:hex_bytes"},
            "assert":string(),"bounds":string(),"reach":string(),"max_blocks":count(256)
        }}}), &["left_ir","right_ir"])
}

pub(super) fn index_stats(name: &str) -> Value {
    tool(name, "Report index statistics and full index metadata.",
        json!({"format":{"type":"string","enum":["text","json"],"default":"text"},
            "top_globals":{"type":"integer","minimum":0,"description":"Include the N highest-ranked global objects."}}), &[])
}

pub(super) fn trace_audit(name: &str) -> Value {
    tool(name, "Compare startup-bound runtime witnesses with the active static index.", json!({"format":text_format()}), &[])
}

pub(super) fn trace_diff(name: &str) -> Value {
    tool(name, "Subtract inline traces (JSON documents or NDJSON strings). Joins the startup index when present. No paths.",
        crate::trace_diff::schema(&text_format()), &["include"])
}

pub(super) fn audit(name: &str) -> Value {
    tool(name, "Caller statistics, dead-branch & div0 SAT proofs, ROM-table target checks, or write blast-radius by layout with per-write coverage. Only completed writes contribute overlaps. Provenance lists all applicable inside/outside-extent facts. Incomplete coverage cannot prove disjointness. No paths.",
        json!({"mode":{"enum":["outlier_callers","arithmetic_anomalies","rom_table_targets","blast_radius"]},"format":text_format(),
            "min_callers":{"type":"integer","minimum":2},"min_majority":{"type":"number","exclusiveMinimum":0.5,"maximum":1},
            "exclude_pointers":{"type":"boolean"},
            "functions":{"type":"array","maxItems":audit::MAX_FUNCTIONS,
                "items":{"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK}},
            "max_functions":count(audit::MAX_FUNCTIONS),"max_results":count(audit::MAX_RESULTS),
            "per_function_ticks":{"type":"integer","minimum":1,"description":"Clamped to max_ticks; defaults to 250000 on sweeps and the full allowance on targeted audits."},
            "include_trap_guards":boolean(),"divisions_only":boolean(),
            "max_ticks":{"type":"integer","minimum":1,"maximum":ir_sat::path::Limits::default().max_ticks},
            "max_oob_indices":count(audit::MAX_OOB_INDICES),
            "site":{"type":"string","maxLength":64,"pattern":NON_BLANK,"description":"Hex PC[/ctxN] or CTX:PC; defaults to the function context."},
            "index_range":{"type":"string","maxLength":64,"pattern":NON_BLANK}}), &["mode"])
}

pub(super) fn find_symbols(name: &str) -> Value {
    tool(name, "Search raw and demangled function names and object names.",
        json!({"pattern": string(), "json": {"type": "boolean"}}), &["pattern"])
}

pub(super) fn query_function(name: &str) -> Value {
    function_tool(name, "Report a function's recorded signature, effects, accesses, returns and shapes (compact text by default; verbose expands all transfer sites, continuation reads, and raw stored diagnostics).",
        "selector", json!({"format": text_format(), "verbose": boolean()}), &[])
}

pub(super) fn query_index(name: &str) -> Value {
    tool(name, "Run a read-only index query; --call-paths takes FROM and TO separated by a newline. \
        Filter callees with include_local, indirect sites with open_only/slot/vptr (signed byte hex offsets) and limit/result_offset, \
        --xrefs with exact_only, --refs-from with preview (startup-bound image only), --field-search with width/reads_only/writes_only/evidence/limit/result_offset, \
        --table-entries with limit/result_offset/witness_limit, and call paths or transitive effects with max_depth. \
        Global queries accept include_possible, selector_breakdown, reads_only or writes_only, and offset.",
        json!({"option": {"type": "string", "enum": QUERY_OPTIONS}, "arg": string(), "format": text_format(),
            "include_local":boolean(),"open_only":boolean(),"exact_only":boolean(),"preview":boolean(),
            "max_depth":{"type":"integer","minimum":0},
            "include_possible":boolean(),"selector_breakdown":boolean(),"reads_only":boolean(),"writes_only":boolean(),
            "offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "slot":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "vptr":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "width":{"type":"integer","minimum":1},
            "evidence":{"type":"string","enum":["all","sites","shapes"]},
            "limit":{"type":"integer","minimum":0},
            "result_offset":{"type":"integer","minimum":0},
            "by_loss": boolean(), "witness_limit": witness_limit(), "all_witnesses": all_witnesses()}), &["option"])
}

pub(super) fn query_field_deps(name: &str) -> Value {
    tool(name, "Follow observed read-to-write payload dependencies. Offset queries separate possible_unbounded modular matches from exact or bounded starts.",
        json!({"selector":subject(),"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "direction":{"enum":["backward","forward"]},"effect":{"enum":["decrease","increase","zero","any"]},
            "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":text_format()}), &["selector"])
}

pub(super) fn query_field_accesses(name: &str) -> Value {
    tool(name, "Observed direct sites and constant-routed callers of a global, table or function input.",
        json!({"selector":subject(),"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "writes_only":boolean(),"reads_only":boolean(),"format":text_format()}), &["selector"])
}

pub(super) fn query_layout(name: &str) -> Value {
    tool(name, "Static fields and shapes, plus observed-runtime overlays from startup --trace and optional --snapshot.",
        json!({"selector":subject(),"format":text_format()}), &["selector"])
}

pub(super) fn query_touches(name: &str) -> Value {
    tool(name, "Intersect direct-call neighborhoods of globals, ranges, entries and fields. Filters by the startup trace when bound.",
        json!({"landmarks":{"type":"array","minItems":1,"maxItems":MAX_LANDMARKS,"items":subject()},
            "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":text_format()}), &["landmarks"])
}

pub(super) fn open_breakdown(name: &str) -> Value {
    tool(name, "Partition open indirect sites by evidence or loss. CLI parity applies to untruncated output; all_witnesses still observes the server output cap (default 64 KiB).",
        json!({"format": text_format(), "by_loss": boolean(), "witness_limit": witness_limit(), "all_witnesses": all_witnesses()}), &[])
}

pub(super) fn index_scorecard(name: &str) -> Value {
    tool(name, "Report deterministic index evaluation metrics as JSON.", json!({}), &[])
}

pub(super) fn query_call_sites(name: &str) -> Value {
    function_tool(name, "Report paired arguments at known direct call sites of an indexed target.",
        "target", json!({}), &[])
}

pub(super) fn read_image_bytes(name: &str) -> Value {
    let mut def = tool(name, "Read initial bytes from the guest image bound at startup (or an active in-memory revision_id); optional words decodes complete target-endian u64/u32 words while keeping raw bytes and qualifications. Never reads a request-supplied path. Accepts 'address' or alias 'addr'.",
        json!({"address": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "addr": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "length": {"type": "integer", "minimum": 1, "maximum": image_bytes::MAX_LENGTH},
            "words": {"type": "string", "enum": ["u32", "u64"]},
            "revision_id": string()}), &["length"]);
    def["inputSchema"]["anyOf"] = json!([{"required": ["address"]}, {"required": ["addr"]}]);
    def
}

pub(super) fn disasm_around_pc(name: &str) -> Value {
    let mut def = tool(name, "Disassemble concrete mapped executable bytes around an address (zero new crates; uses iced-x86 Intel formatter, unarm, and MIPS BE word/delay-slot formatter). On x86-64, backward context anchors strictly at a containing function start; otherwise decodes forward only with a warning. Accepts 'address' or alias 'addr'.",
        json!({
            "address": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "addr": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "context": {"type": "integer", "minimum": 0, "maximum": 1},
            "before": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_BEFORE},
            "after": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_AFTER},
            "max_bytes": {"type": "integer", "minimum": 1, "maximum": crate::disasm::MAX_BYTES_CAP},
            "include_l0": boolean(),
            "format": text_format(),
            "revision_id": string()
        }), &[]);
    def["inputSchema"]["anyOf"] = json!([{"required": ["address"]}, {"required": ["addr"]}]);
    def
}

pub(super) fn search_image(name: &str) -> Value {
    tool(name, "Search concrete mapped spans of the startup-bound guest image for text (expanding suffix hits to containing literals), raw hex bytes, or ABI-aware pointer candidates. Correlates with the startup index when bound; never reads a request-supplied path.",
        json!({
            "text": string(),
            "bytes": string(),
            "pointer": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "encoding": {"type": "string", "enum": ["all", "utf8", "utf16le", "utf16be"]},
            "ignore_case": boolean(),
            "scope": {"type": "string", "enum": ["readonly", "initial"]},
            "referenced": boolean(),
            "limit": {"type": "integer", "minimum": 0},
            "result_offset": {"type": "integer", "minimum": 0},
            "format": text_format(),
            "revision_id": string()
        }), &[])
}

pub(super) fn eval_function(name: &str) -> Value {
    tool(name, "Evaluate a function in the guest image bound at startup (or an in-memory revision_id, marking base index joins unavailable).",
        json!({"entry": entry(), "regs": regs(), "buffers": buffers(), "memory": memory(), "alloc": literal(), "free": literal(),
            "max_steps": count(eval::MAX_STEPS), "assume_default_mxcsr": boolean(), "stop_at": literal(),
            "inspect_mem": inspections(), "smt_concretize": string(), "include_initial_data": boolean(),
            "revision_id": string()}), &["entry"])
}

pub(super) fn eval_snapshot(name: &str) -> Value {
    tool(name, "Evaluate a captured invocation by ID from the trace bound at startup. Optional entry must match the captured PC.",
        json!({"snapshot_id": string(), "entry":entry(), "assume_default_mxcsr":boolean(),
            "regs": {"type": "object", "additionalProperties": literal()},
            "max_steps": count(eval::MAX_STEPS), "stop_at": literal(),
            "inspect_mem": {"type": "array", "items": string(), "maxItems": eval::MAX_INSPECTIONS}}), &["snapshot_id"])
}

pub(super) fn eval_call_sites(name: &str) -> Value {
    function_tool(name, "Evaluate paired direct call-site inputs from the active index in its matching startup-bound image.",
        "target", json!({"force": boolean(), "max_steps": count(eval::MAX_STEPS),
            "max_total_steps": count(eval::MAX_TOTAL_STEPS), "max_sites": count(eval::MAX_SITES),
            "assume_default_mxcsr": boolean(), "include_initial_data": boolean()}), &[])
}

pub(super) fn decompile_pseudo(name: &str) -> Value {
    inspection_tool(name, "Render a function from the startup-bound guest image and active index/overlay (or an in-memory revision_id, rebinding Overlay v2 read-only and marking base index joins unavailable). Startup --assume-default-mxcsr only binds Receipt v5 session policy; pass assume_default_mxcsr: true explicitly per call if desired.",
        json!({"strict": boolean(), "verbose": boolean(), "smt_prune": boolean(),
            "around_pc": {"type": "string", "description": "Focus on a flat block window around 0xPC[/ctxN]."},
            "blocks": {"type": "string", "description": "Comma-separated flat block IDs (e.g. bb0,bb3)."},
            "radius_blocks": {"type": "integer", "minimum": 0, "description": "BFS radius around around_pc (default 2)."},
            "limit_blocks": {"type": "integer", "minimum": 1, "description": "Maximum blocks in the rendered window."},
            "revision_id": string()}), &[], true)
}

pub(super) fn export_ir(name: &str) -> Value {
    inspection_tool(name, "Export structured L1 JSON from the startup-bound guest image (or an in-memory revision_id) and optional matching index.",
        json!({"revision_id": string()}), &[], true)
}

pub(super) fn slice_function(name: &str) -> Value {
    inspection_tool(name, "Compute a directional slice from the startup-bound guest image.",
        json!({"direction": {"type": "string", "enum": ["backward", "forward"]},
            "seed": {"type": "string", "pattern": NON_BLANK,
                "description": format!("Printable slice selector, at most {SELECTOR_BYTES} UTF-8 bytes: {}", slice_view::SELECTORS)},
            "format": {"type": "string", "enum": ["text", "json", "pseudo"]},
            "strict_flat_memory": boolean(), "full_memory": boolean(),
            "radius_blocks": {"type": "integer", "minimum": 0, "description": "BFS radius inside retained blocks for format='pseudo'."},
            "limit_blocks": {"type": "integer", "minimum": 1, "description": "Maximum retained blocks shown for format='pseudo'."},
            "revision_id": string()}), &["direction", "seed"], true)
}

pub(super) fn specialize_function(name: &str) -> Value {
    inspection_tool(name, "Specialize one canonical L1 root from the startup-bound image (or an in-memory revision_id).",
        json!({"regs": {"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": literal()},
            "format": ir_format(), "include_initial_data": boolean(), "verbose": boolean(), "strict": boolean(),
            "closed_image": boolean(), "inline_leaves": boolean(), "saturate": boolean(), "probe": boolean(), "smt_prune": boolean(),
            "revision_id": string()}), &[], false)
}

pub(super) fn opt_ir(name: &str) -> Value {
    tool(name, "Optimize verified inline L1 IR without an image or disk access.",
        json!({"ir": inline_ir(), "specialize": boolean(), "simplify": boolean(), "cse": boolean(), "saturate": boolean(), "probe": boolean(), "smt_prune": boolean(), "validate": boolean(),
            "format": ir_format()}), &["ir"])
}

pub(super) fn eval_ir(name: &str) -> Value {
    tool(name, "Evaluate inline L1 in scratch memory, or with entry in the startup-bound guest image sandbox.",
        json!({"ir": inline_ir(), "abi": abi_schema(), "args": regs(), "regs": regs(), "buffers": buffers(),
            "entry": literal(), "inputs": {"type": "object", "propertyNames": {"pattern": "^[0-9]+$"}, "additionalProperties": literal()}, "include_initial_data": boolean(), "assume_default_mxcsr": boolean(),
            "inspect_mem": inspections(), "max_steps": count(eval::MAX_STEPS), "format": text_format()}), &["ir"])
}

pub(super) fn learn_machine(name: &str) -> Value {
    tool(name, "Learn a reset machine from the startup-bound image and a bounded inline contract; no bodies or paths.",
        json!({"contract": learn_schema(&literal(), &regs()), "assume_default_mxcsr": boolean(),
            "include_initial_data": boolean(), "format": text_format()}), &["contract"])
}

pub(super) fn challenge_observation(name: &str) -> Value {
    proof_tool(name, "Check an observation at an exact instruction phase in the startup image.",
        json!({
            "observation": observation_schema(),
            "require_reachable": boolean(), "format": text_format(), "ram": boolean(), "private_stack": boolean(),
            "assume_aligned_loads": boolean(), "assume_default_mxcsr": boolean(),
        }), &["observation"])
}

pub(super) fn explain_why(name: &str) -> Value {
    let mut definition = function_tool(name, "Explain recorded bindings, proof obligations, premises and replay provenance in the startup image or an indirect site in the startup index. A unique indirect_site 0xPC needs no selector. For bbN and all other queries:",
        "target", json!({
            "kind": {"type": "string", "enum": ["guarded_return", "guarded-return", "l3_projection", "l3-projection",
                "smt_proof", "smt-proof", "smt-prune", "indirect_site", "indirect-site"]},
            "site": string(), "value": string(), "format": text_format(), "ram": boolean(), "private_stack": boolean(),
            "synthesize": boolean(), "verify": boolean(),
            "assume_aligned_loads": boolean(), "assume_default_mxcsr": boolean(),
        }), &["kind"]);
    definition["inputSchema"]["oneOf"].as_array_mut().expect("selector alternatives").push(json!({"required":["site"],
        "properties":{"kind":{"enum":["indirect_site","indirect-site"]},"site":{"pattern":"^0[xX][0-9a-fA-F]+(?:/ctx[0-9]+)?$"}},
        "not":{"anyOf":[{"required":["target"]},{"required":["selector"]}]}}));
    definition
}

pub(super) fn check_tool(name: &str, kind: CheckKind, description: &str) -> Value {
    let mut check = proof_tool(name, &format!("{description} Machine queries use the immutable startup proof session. Startup --assume-default-mxcsr does not auto-enable per-call checks; pass assume_default_mxcsr: true explicitly. Alternatively pass inline IR instead of a function selector."),
        json!({"ir": inline_ir(), "query": string(),
        "format": text_format(), "require_reachable": boolean(),
        "max_steps": count(DEFAULT_REPLAY_STEPS),
        "inline_depth": {"type": "integer", "minimum": 0, "maximum": MAX_INLINE_DEPTH},
        "private_stack": boolean(), "ram": boolean(),
        "assume_aligned_loads": boolean(), "assume_default_mxcsr": boolean(),
        "revision_id": string(),
    }), &["query"]);
    check["inputSchema"]["oneOf"].as_array_mut().expect("functional selectors").push(json!({"required":["ir"]}));
    if matches!(kind, CheckKind::Reach | CheckKind::Bounds) {
        check["inputSchema"]["properties"]["use_caller_ranges"] = json!({"type":"boolean",
            "description":"Condition the result on observed argument ranges from the startup index."});
    }
    if matches!(kind, CheckKind::Reach) {
        check["inputSchema"]["properties"]["emit_seed"] = json!({"type":"boolean",
            "description":"Include a replayed guest witness seed inline (JSON output only)."});
    } else if !matches!(kind, CheckKind::Sink) {
        check["inputSchema"]["properties"]["block"] = string();
    }
    if matches!(kind, CheckKind::Reach | CheckKind::Bounds | CheckKind::Assert) {
        check["inputSchema"]["properties"]["synthesize"] = json!({"type":"boolean",
            "description":"Refine residual loop queries and return tactic outcomes inline; no output path."});
    }
    check
}

pub(super) fn scaffold_machine(name: &str) -> Value {
    let selector = subject();
    let mut definition = tool(name,
        "Suggest a JSON machine contract from the active index. Review candidate cells, reset bases, inputs and helper assumptions before use. No paths.",
        json!({"entry":selector,"handlers":{"type":"array","minItems":1,"maxItems":learn::MAX_HANDLERS,"items":selector},
            "format":{"const":"json"}}), &[]);
    definition["inputSchema"]["oneOf"] = json!([{"required":["entry"]},{"required":["handlers"]}]);
    definition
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
    let selected_trace = json!({"type": "object", "additionalProperties": false,
        "required": ["kind"], "oneOf": [{"required":["pc"]}, {"required":["record"]}],
        "properties": {"kind": {"const": "trace"}, "pc": pc, "record": {"type": "integer", "minimum": 0}}});
    let selected_overlay = json!({"type": "object", "additionalProperties": false,
        "required": ["kind"], "oneOf": [{"required":["pc"]}, {"required":["record"]}, {"required":["id"]}],
        "properties": {"kind": {"const": "overlay"}, "pc": pc, "record": {"type": "integer", "minimum": 0},
            "id": text(challenge::MAX_SOURCE_BYTES)}});
    json!({"oneOf": [
        {"type": "object", "additionalProperties": false, "required": ["kind", "pc", "claim"],
            "properties": {"kind": {"const": "inline"}, "pc": pc, "claim": text(challenge::MAX_CLAIM_BYTES),
                "observed_value": text(challenge::MAX_VALUE_BYTES), "source": text(challenge::MAX_SOURCE_BYTES)}},
        selected_trace, selected_overlay
    ]})
}

fn abi_schema() -> Value { json!({"type": "string", "enum": ["sysv", "win64", "o32", "aapcs"]}) }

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

fn provenance() -> Value {
    json!({"type": "string", "enum": ["analyst", "agent", "evaluated-constant", "rtti", "debug-info"]})
}

pub(super) fn annotate_symbol(name: &str) -> Value {
    tool(name, "Record a presentation-only function or global label in the startup-bound overlay.",
        json!({"kind": {"type": "string", "enum": ["function", "global"]}, "target": string(),
            "name": string(), "comment": string(), "param_names": {"type": "object", "additionalProperties": string()},
            "param_types": {"type": "object", "additionalProperties": string()},
            "provenance": provenance()}), &["kind", "target"])
}

pub(super) fn define_struct(name: &str) -> Value {
    tool(name, "Record presentation-only structure fields; offsets and sizes are in bytes, widths in bits.",
        json!({"name": string(), "size": {"type": "integer", "minimum": 1}, "fields": {"type": "array", "items": {
            "type": "object", "additionalProperties": false, "required": ["offset", "width", "name"],
            "properties": {"offset": {"type": "integer"}, "width": {"type": "integer", "minimum": 8, "maximum": 65528, "multipleOf": 8},
                "name": string(), "type_hint": string(), "comment": string()}
        }}, "provenance": provenance()}), &["name", "fields"])
}

pub(super) fn add_site_note(name: &str) -> Value {
    tool(name, "Record an observation at an instruction in the startup-bound overlay.",
        json!({"function": string(), "pc": string(), "comment": string(), "decoded_string": string(),
            "evaluated_bytes_hex": string(), "provenance": provenance()}), &["function", "pc"])
}

pub(super) fn workspace_status(name: &str) -> Value {
    tool(name, "Read the durable revision, store counts, and undo depth of the startup-bound presentation workspace.",
        json!({}), &[])
}

pub(super) fn workspace_undo(name: &str) -> Value {
    tool(name, "Conflict-aware undo of the latest presentation edit transaction on the startup-bound workspace.",
        json!({"expected_revision": {"type": "integer", "minimum": 0}}), &[])
}

pub(super) fn workspace_reload(name: &str) -> Value {
    tool(name, "Reload the startup-bound presentation overlay and hypotheses from disk under a shared lock without mutating semantic state.",
        json!({}), &[])
}

pub(super) fn workspace_refresh(name: &str) -> Value {
    tool(name, "Inspect workspace provenance against startup-bound identity, premises, and presentation revision without swapping semantic state. Reports 'semantic_rebuild' on mismatch/missing provenance or 'unverified' when archive/QIDX/project/placement paths are not bound in MCP (use `custom-ir workspace plan` for full verification).",
        json!({}), &[])
}

pub(super) fn workspace_premise_accept(name: &str) -> Value {
    tool(name, "Explicitly accept one supported typed premise (currently default_mxcsr) by matching proposal_id in assumptions.jsonl.",
        json!({"proposal_id": string()}), &["proposal_id"])
}

pub(super) fn workspace_premise_revoke(name: &str) -> Value {
    tool(name, "Explicitly revoke a previously accepted typed premise (currently default_mxcsr).",
        json!({"premise": string()}), &["premise"])
}

pub(super) fn assumption_add(name: &str) -> Value {
    tool(name, "Record a typed assumption proposal in assumptions.jsonl through the locked workspace transaction engine. Proposals never take effect until explicitly accepted via workspace_premise_accept.",
        json!({
            "id": string(),
            "statement": string(),
            "entry": string(),
            "rationale": string(),
            "provenance": {"type": "string", "enum": ["analyst", "agent", "imported", "observed_hypothesis"]},
        }),
        &["id", "statement"])
}

pub(super) fn assumption_list(name: &str) -> Value {
    tool(name, "List assumption proposals currently recorded in assumptions.jsonl under a shared lock.",
        json!({}), &[])
}

pub(super) fn overlay_apply_batch(name: &str) -> Value {
    tool(name, "Atomically apply a batch of typed Overlay v2 EditOp items (structs, enums, globals, functions, locals, site notes, hypotheses, assumption proposals) through the locked transaction engine with undo journal support. Non-authoritative presentation only.",
        json!({
            "ops": {"type": "array", "minItems": 1, "maxItems": 4096, "items": {"type": "object"}},
            "policy": {"type": "string", "enum": ["fail", "skip", "merge", "replace"]},
            "expected_revision": {"type": "integer", "minimum": 0},
            "dry_run": {"type": "boolean"},
        }),
        &["ops"])
}

fn strings(max: usize) -> Value { json!({"type":"array","maxItems":max,"items":{"type":"string"}}) }

fn runtime_args() -> Value {
    json!({"type":"array","maxItems":MAX_ARGUMENTS,"items":{"type":"string"},
        "description":format!("Arguments for the startup executable, each at most {MAX_ARGUMENT_BYTES} UTF-8 bytes.")})
}

fn observation_properties() -> Value {
    json!({"plan_open":{"type":"boolean"},"plan_all":{"type":"boolean"},
        "probes":strings(MAX_PROBES),"watches":strings(MAX_PROBES),"max_events":count(MAX_EVENTS),"timeout_ms":count(MAX_TIMEOUT_MS)})
}

fn plan_exclusion() -> Value {
    json!([{"not":{"required":["plan_open","plan_all"],"properties":{"plan_open":{"const":true},"plan_all":{"const":true}}}}])
}

pub(super) fn runtime_plan_probes(name: &str) -> Value {
    tool(name, "Plan deterministic observations from the startup index, without running a process.",
        json!({"target":{"type":"string"},"open_only":{"type":"boolean"},"include_global_writes":{"type":"boolean"},
            "max_probes":count(MAX_PROBES)}), &[])
}

pub(super) fn runtime_probe(name: &str) -> Value {
    let mut probe = observation_properties();
    probe["args"] = runtime_args();
    let mut definition = tool(name, "Collect typed runtime observations on the startup ELF.", probe, &[]);
    definition["inputSchema"]["allOf"] = plan_exclusion();
    definition
}

pub(super) fn runtime_diff_exec(name: &str) -> Value {
    let mut definition = tool(name, "Compare native execution with lifted IR at the same function return.",
        json!({"symbol":{"type":"string"},"entry":{"type":"string","description":"Link-time hexadecimal ELF address; static@HEX includes the analysis load base."},
            "mem_span":strings(MAX_SPANS),"mem_abs":strings(MAX_SPANS),"stack_bytes":count(MAX_STACK_BYTES),
            "max_steps":count(MAX_STEPS),"timeout_ms":count(MAX_TIMEOUT_MS),"chase_depth":count(MAX_CHASE_DEPTH),"args":runtime_args()}), &[]);
    definition["inputSchema"]["oneOf"] = json!([{"required":["symbol"]},{"required":["entry"]}]);
    definition
}

pub(super) fn runtime_diverge(name: &str) -> Value {
    let mut observe = observation_properties();
    let args = runtime_args();
    observe["run_a"] = args.clone();
    observe["run_b"] = args;
    let mut definition = tool(name, "Compare native observations from two argument lists on the startup ELF.", observe, &["run_a", "run_b"]);
    definition["inputSchema"]["allOf"] = plan_exclusion();
    definition
}

pub(super) fn proof_lemma(name: &str) -> Value {
    tool(name, "Prove universal equations over typed Axiom/EntropySource premises via ir_sat::theorem::prove_lemma, preserving Conditional trust and AbstractCountermodel diagnostics.",
        json!({"axioms":{"type":"array","items":{"type":"object"}},"lemmas":{"type":"array","items":{"type":"object"}}}),
        &["lemmas"])
}

pub(super) fn proof_propose(name: &str) -> Value {
    tool(name, "Validate untrusted v2 runtime evidence or candidate IR syntax. Dispatches bind only as Conditional binary premises.",
        json!({"format":{"const":"custom-ir-proof-propose-v2"},"epistemic_status":{"const":"untrusted_proposal"},
            "candidate_spec_ir":{"type":["string","null"]},"label":{"type":["string","null"]},
            "image":{"type":["object","null"]},"session":{"type":["integer","null"]},"branch":{"type":["integer","null"]},
            "ancestry":{"type":"array"},"interval":{"type":["object","null"]},"dispatches":{"type":"array"},
            "excluded":{"type":"array"},"completeness":{"type":["object","null"]},"seed":{"type":["object","null"]}}),
        &["format"])
}

pub(super) fn proof_compare(name: &str) -> Value {
    let side = json!({
        "type": "object",
        "additionalProperties": false,
        "properties": {
            "mode": {"type": "string", "enum": ["arm", "thumb"]},
            "symbol": string(),
            "entry": string(),
        },
        "oneOf": [
            {"required": ["symbol"], "not": {"required": ["entry"]}},
            {"required": ["entry"], "not": {"required": ["symbol"]}}
        ]
    });
    let options = json!({
        "type": "object",
        "additionalProperties": false,
        "properties": {
            "canonical_inputs": boolean(),
            "assume_default_mxcsr": boolean(),
            "observe": {"type": "string", "enum": ["return", "events", "ram"]},
            "registers": {"type": "array", "items": string()},
            "check_callee_saved": boolean(),
            "zero_extend": {"type": "array", "items": string()},
            "private_stack": string(),
            "left_table": string(),
            "right_table": string(),
            "assert": string(),
            "bounds": string(),
            "reach": string(),
            "max_blocks": {"type": "integer", "minimum": 1, "maximum": 256},
            "ram": {"type": "array", "items": string()},
            "init_reg": {"type": "array", "items": string()},
            "format": {"type": "string", "enum": ["json"]},
        }
    });
    tool(name, "Compare two symbols/entries inside the startup-bound image (provide left and right selector objects; when revision_id is supplied, right compares the patched ImageRevision against left's BaseImage, and options.check_callee_saved expands ABI callee-saved GPRs; zero request-supplied paths). Use compare_functions for inline IR. Always emits JSON. Pass assume_default_mxcsr: true explicitly in options when desired.",
        json!({"left": side, "right": side, "options": options, "revision_id": string()}),
        &["left", "right"])
}

fn patch_edit_schema() -> Value {
    json!({
        "type": "object",
        "additionalProperties": false,
        "properties": {
            "addr": string(),
            "original_hex": string(),
            "replacement_hex": string(),
            "label": string()
        },
        "required": ["addr", "original_hex", "replacement_hex"]
    })
}

pub(super) fn patch_create(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Create a bounded in-memory ImageRevision (max 16 revisions, max 64 KiB total patch bytes) over the startup-bound image without modifying disk binaries. Omit `name` for memory-only revisions; supplying `name` persists exclusively under patches/<name>.json (pass overwrite=true to replace an existing patch) and requires --writable-patches (with --project or --overlay) or --project + --writable-overlay at startup.",
        json!({"edits": {"type": "array", "minItems": 1, "maxItems": 4096, "items": patch_edit_schema()}, "name": patch_name, "overwrite": boolean()}),
        &["edits"])
}

pub(super) fn patch_apply_inline(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Compose additional inline edits onto base_revision_id (or 'base') to derive a new immutable in-memory ImageRevision. Omit `name` for memory-only revisions; supplying `name` persists exclusively under patches/<name>.json (pass overwrite=true to replace) and requires writable patch flags at startup.",
        json!({"base_revision_id": string(), "edits": {"type": "array", "minItems": 1, "maxItems": 4096, "items": patch_edit_schema()}, "name": patch_name, "overwrite": boolean()}),
        &["edits"])
}

pub(super) fn patch_load(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Load a named patch set from the bound workspace's patches/<name>.json into the in-memory RevisionStore (verifying base SHA-1 and target). Never accepts arbitrary paths.",
        json!({"name": patch_name}),
        &["name"])
}

pub(super) fn patch_export(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Persist an in-memory ImageRevision to patches/<name>.json inside the startup workspace (requires --writable-patches or --project + --writable-overlay; refuses overwrite unless overwrite=true; never modifies original input binaries).",
        json!({"revision_id": string(), "name": patch_name, "overwrite": boolean()}),
        &["revision_id", "name"])
}

pub(super) fn patch_list(name: &str) -> Value {
    tool(name, "List active in-memory ImageRevisions, limits, and any skipped startup patch files.", json!({}), &[])
}

pub(super) fn patch_inspect(name: &str) -> Value {
    tool(name, "Inspect edits, affected base symbols, and diff for an in-memory revision_id.",
        json!({"revision_id": string(), "compare_revision_id": string()}),
        &["revision_id"])
}

pub(super) fn patch_drop(name: &str) -> Value {
    tool(name, "Drop an in-memory ImageRevision without touching disk.",
        json!({"revision_id": string()}),
        &["revision_id"])
}

pub(super) fn runtime_session_start(name: &str) -> Value {
    let mut def = tool(name, "Start a persistent interactive runtime session over IRPB v8 using the startup-bound executable (--elf for linux/gdb, --rom/--real for gba/gdb, --pe/--n64 for gdb) and default colocated adapter. The gdb backend accepts loopback endpoints (127.0.0.1:<port> / [::1]:<port>) only, and optionally attests against an in-memory revision_id.",
        json!({"backend":{"type":"string","enum":["linux","gba","gdb"]},"args":runtime_args(),"max_events":count(MAX_EVENTS),"max_steps":count(MAX_STEPS),"boot_frames":{"type":"integer","minimum":0,"maximum":30000},"timeout_ms":count(60000),"gdb_endpoint":string(),"runtime_base":string(),"allow_unverified":{"type":"boolean"},"revision_id":string()}),
        &[]);
    def["inputSchema"]["allOf"] = json!([
        {"if": {"properties": {"backend": {"const": "linux"}}, "required": ["backend"]}, "then": {"properties": {"timeout_ms": {"maximum": MAX_TIMEOUT_MS}}, "not": {"anyOf": [{"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}]}}},
        {"if": {"properties": {"backend": {"const": "gba"}}, "required": ["backend"]}, "then": {"properties": {"timeout_ms": {"maximum": 60000}}, "not": {"anyOf": [{"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}]}}},
        {"if": {"anyOf": [{"properties": {"backend": {"const": "gdb"}}, "required": ["backend"]}, {"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}]}, "then": {"properties": {"timeout_ms": {"minimum": 100, "maximum": 60000}, "args": {"maxItems": 0}}, "not": {"anyOf": [{"required": ["max_steps"]}, {"required": ["boot_frames"]}]}, "required": ["gdb_endpoint"]}}
    ]);
    def
}

pub(super) fn runtime_session_inspect(name: &str) -> Value {
    let mem_item = json!({"anyOf": [
        {"type": "string", "description": "Address range in ADDR:LEN form (e.g. '0x401000:16')."},
        {"type": "object", "additionalProperties": false, "required": ["addr", "len"],
         "properties": {"addr": string(), "len": {"type": "integer", "minimum": 1, "maximum": 65536}}}
    ]});
    tool(name, "Read registers (both r<N> and canonical named_registers), memory slices ('ADDR:LEN' or {addr, len}), address_space, revision_history, loaded objects, epochs, or drained events from a live runtime session. On GDB, writable=false is accompanied by permissions='unknown'.",
        json!({"session_id":{"type":"integer","minimum":1},"registers":strings(64),"memory":{"type":"array","maxItems":64,"items":mem_item},"include_objects":{"type":"boolean"},"include_events":{"type":"boolean"}}),
        &["session_id"])
}

pub(super) fn runtime_session_control(name: &str) -> Value {
    let mut def = tool(name, "Control a live runtime session: install/remove exec, transfer, or watch probes; step; continue to PC/return/exit; checkpoint/restore/release; write memory or registers; diff live executable bytes vs base (diff_live, strictly read-only); apply a revision (with optional expected_live_revision_id or from_observed recovery); list/select threads; interrupt (synchronous stop-state query on stopped adapter; async Ctrl-C happens automatically when a run hits timeout_ms); or set GBA keys.",
        json!({
            "session_id": {"type": "integer", "minimum": 1},
            "action": {"type": "string", "enum": ["install_probe", "install_transfer_probe", "install_watch", "remove_probe", "step", "continue_to_pc", "continue_to_return", "continue_to_exit", "checkpoint", "restore", "release_checkpoint", "set_keys", "write_memory", "write_regs", "diff_live", "apply_revision", "list_threads", "select_thread", "interrupt"]},
            "addr": {"type": "string", "description": "Hexadecimal guest address (module coordinates for probes/continue_to_pc; runtime address for write_memory/watch)."},
            "context": {"type": "integer", "minimum": 0, "maximum": 1},
            "kind": {"type": "string", "enum": ["indirect_call", "indirect_jump", "direct_call"]},
            "regs": strings(64),
            "mode": {"type": "string", "enum": ["stream", "record", "break", "stop"]},
            "len": {"type": "integer", "minimum": 1, "maximum": 65536},
            "access": {"type": "string", "enum": ["r", "read", "w", "write", "rw", "read_write"]},
            "probe_id": {"type": "integer", "minimum": 1},
            "steps": count(MAX_STEPS),
            "sentinel_lr": string(),
            "checkpoint_id": {"type": "integer", "minimum": 1},
            "mask": string(),
            "hex": string(),
            "registers": {"type": "object", "additionalProperties": string(), "description": "Map of register name to decimal/0x-hex value (for >64-bit registers such as xmm0 or ymm0h, pass a 0x-hex value fitting the register width)."},
            "thread_id": string(),
            "max_bytes": {"type": "integer", "minimum": 1, "maximum": 65536},
            "revision_id": string(),
            "expected_live_revision_id": string(),
            "from_observed": {"type": "boolean"}
        }),
        &["session_id", "action"]);
    def["inputSchema"]["allOf"] = json!([
        {"if": {"properties": {"action": {"const": "install_probe"}}}, "then": {"required": ["addr"]}},
        {"if": {"properties": {"action": {"const": "install_transfer_probe"}}}, "then": {"required": ["addr"]}},
        {"if": {"properties": {"action": {"const": "install_watch"}}}, "then": {"required": ["addr", "len"]}},
        {"if": {"properties": {"action": {"const": "remove_probe"}}}, "then": {"required": ["probe_id"]}},
        {"if": {"properties": {"action": {"const": "continue_to_pc"}}}, "then": {"required": ["addr"]}},
        {"if": {"properties": {"action": {"const": "restore"}}}, "then": {"required": ["checkpoint_id"]}},
        {"if": {"properties": {"action": {"const": "release_checkpoint"}}}, "then": {"required": ["checkpoint_id"]}},
        {"if": {"properties": {"action": {"const": "set_keys"}}}, "then": {"required": ["mask"]}},
        {"if": {"properties": {"action": {"const": "write_memory"}}}, "then": {"required": ["addr", "hex"]}},
        {"if": {"properties": {"action": {"const": "write_regs"}}}, "then": {"required": ["registers"]}},
        {"if": {"properties": {"action": {"const": "apply_revision"}}}, "then": {"required": ["revision_id"]}},
        {"if": {"properties": {"action": {"const": "select_thread"}}}, "then": {"required": ["thread_id"]}}
    ]);
    def
}

pub(super) fn runtime_session_close(name: &str) -> Value {
    tool(name, "Close a persistent runtime session and immediately reap its child adapter process.",
        json!({"session_id":{"type":"integer","minimum":1}}),
        &["session_id"])
}

pub(super) fn runtime_session_extract_observations(name: &str) -> Value {
    tool(name, "Select a branch and (after, through] interval as untrusted v2 evidence. For an entry seed, supply both snapshot_id and entry.",
        json!({"session_id":count(u64::MAX),"label":string(),"branch":count(u64::MAX),"after":count(u64::MAX),
            "through":count(u64::MAX),"snapshot_id":count(u64::MAX),"entry":{"type":"object","additionalProperties":false,
                "properties":{"context":{"type":"integer","minimum":0,"maximum":u32::MAX},"addr":string()},"required":["context","addr"]}}),
        &["session_id"])
}
