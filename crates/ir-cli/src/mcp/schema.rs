//! Tool metadata and input schemas, in protocol publication order.
use serde_json::{Value, json};
use crate::{audit, challenge, eval, image_bytes::{self, SELECTOR_BYTES}, inspect::slice_view, learn, standalone};
use crate::check::{DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH};
use super::{grouped_options, has_index_metadata, option_field, overlay};
use super::query::{MAX_HOPS, MAX_LANDMARKS, QUERY_OPTIONS};

pub(super) fn tool(name: &str, description: &str, properties: Value, required: &[&str]) -> Value {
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

pub(super) fn tools(writable: bool, indexed: bool, live_runtime: bool) -> Value {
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
            json!({"ir": ir, "query": string,
            "format": format, "require_reachable": boolean,
            "max_steps": count(DEFAULT_REPLAY_STEPS),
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
        } else {
            check["inputSchema"]["properties"]["block"] = string.clone();
        }
        if name != "check_depends_on" {
            check["inputSchema"]["properties"]["synthesize"] = json!({"type":"boolean",
                "description":"Refine residual loop queries and return tactic outcomes inline; no output path."});
        }
        tools.push(check);
    }
    if writable { tools.extend(overlay::tools()); }
    tools.extend(super::runtime::tools(indexed, live_runtime));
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
