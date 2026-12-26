//! MCP input schemas and shared option/metadata decoration.
use serde_json::{Value, json};
use crate::{audit, challenge, eval, image_bytes::{self, SELECTOR_BYTES}, inspect::slice_view, learn, standalone};
use crate::check::{DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH};
use crate::{check::CheckKind, runtime::{MAX_ARGUMENTS, MAX_CHASE_DEPTH, MAX_EVENTS, MAX_PROBES, MAX_SPANS, MAX_STACK_BYTES, MAX_STEPS, MAX_TIMEOUT_MS}};
use super::registry::{self, Metadata, Options, StartupCapabilities};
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
    let mut definition = tool(name, &format!("{description} either {primary} or {alias}."),
        properties, required);
    let schema = &mut definition["inputSchema"];
    schema["properties"][primary] = json!({"type": "string", "pattern": NON_BLANK});
    schema["properties"][alias] = schema["properties"][primary].clone();
    schema["oneOf"] = json!([{"required": [primary]}, {"required": [alias]}]);
    definition
}

fn inspection_tool(name: &str, description: &str, mut properties: Value, required: &[&str], has_view: bool) -> Value {
    properties["max_functions"] = json!({"type":"integer","minimum":1,
        "maximum":ir_analysis::discover::Limits::default().max_functions});
    properties["root_only"] = json!({"type":"boolean","default":true});
    properties["assume_default_mxcsr"] = json!({"type":"boolean"});
    properties["assume_aligned_loads"] = json!({"type":"boolean"});
    if has_view {
        properties["view"] = json!({"type":"string","enum":["canonical","guided","clean"]});
        properties["mem2reg"] = json!({"type":"boolean"});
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
        props["options"] = json!({"type":"object"});
    } else if options == Options::Grouped {
        let props = &mut tool["inputSchema"]["properties"];
        let uses_caller_ranges = props.get("use_caller_ranges").is_some();
        props["options"] = json!({"type":"object"});
        if uses_caller_ranges {
            tool["inputSchema"]["allOf"] = json!([{
                "if":{"required":["ir"]},
                "then":{"properties":{"use_caller_ranges":{"const":false},
                    "options":{"properties":{"use_caller_ranges":{"const":false}}}}}
            }]);
        }
    }
    if metadata != Metadata::None {
        tool["inputSchema"]["properties"]["include_contracts"] = json!({"type": "boolean"});
    }
}

fn string() -> Value { json!({"type": "string"}) }

fn text_format() -> Value { json!({"type": "string", "enum": ["text", "json"]}) }

fn boolean() -> Value { json!({"type": "boolean"}) }

fn count(max: impl serde::Serialize) -> Value { json!({"type": "integer", "minimum": 1, "maximum": max}) }

fn literal() -> Value { json!({"anyOf": [string(), {"type": "integer", "minimum": 0}]}) }

fn entry() -> Value {
    let mut schema = literal();
    schema["description"] = json!("Symbol or hex address.");
    schema
}

fn memory() -> Value {
    json!({"type":"array","maxItems":eval::MAX_MEMORY_REGIONS,"uniqueItems":true,
        "items":{"type":"string","pattern":"^(?:0[xX])?[0-9a-fA-F]+=(?:[0-9a-fA-F]{2})+$"},
        "description":"Writable ADDR=HEX regions (<=1 MiB total; no overlaps or code shadow)."})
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
    json!({"type": "string", "minLength": 1, "maxLength": standalone::MAX_INLINE_IR_BYTES})
}

fn witness_limit() -> Value {
    json!({"type": "integer", "minimum": 0})
}

fn all_witnesses() -> Value {
    json!({"type": "boolean"})
}

fn subject() -> Value { json!({"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK}) }

pub(super) fn compare_functions(name: &str) -> Value {
    let mut comparison_ir = inline_ir();
    comparison_ir["description"] = json!(format!(
        "L1 IR (<={}B, {} blocks, {} instructions, {} bits, {} lanes).",
        standalone::MAX_INLINE_IR_BYTES, crate::compare::MAX_INLINE_BLOCKS, crate::compare::MAX_INLINE_INSTS,
        standalone::MAX_INLINE_WIDTH, standalone::MAX_INLINE_LANES));
    tool(name, "Compare inline L1 behavior (default: return) or one shared query.",
        json!({"left_ir":comparison_ir,"right_ir":comparison_ir,"options":{"type":"object","additionalProperties":false,"properties":{
            "format":text_format(),"observe":{"enum":["return","events","ram"]},
            "registers":{"type":"array","items":string(),"maxItems":64},
            "zero_extend":{"type":"array","items":string(),"maxItems":64,"description":"regN:bits at entry"},
            "private_stack":{"type":"string","description":"regN:bytes:align[:residue]"},
            "left_table":{"type":"string","description":"hex_address:hex_bytes"},
            "right_table":{"type":"string","description":"hex_address:hex_bytes"},
            "assert":string(),"bounds":string(),"reach":string(),"max_blocks":count(256)
        }}}), &["left_ir","right_ir"])
}

pub(super) fn index_stats(name: &str) -> Value {
    tool(name, "Summarize the index and its contracts.",
        json!({"format":{"type":"string","enum":["text","json"],"default":"text"},
            "top_globals":{"type":"integer","minimum":0}}), &[])
}

pub(super) fn trace_audit(name: &str) -> Value {
    tool(name, "Check --trace against --index. Discrepancies set isError.", json!({"format":text_format()}), &[])
}

pub(super) fn trace_diff(name: &str) -> Value {
    tool(name, "Sum inline JSON/NDJSON hits; drop excluded keys. Up to 64 traces total.",
        crate::trace_diff::schema(&text_format()), &["include"])
}

pub(super) fn audit(name: &str) -> Value {
    tool(name, "Audit --index. Arithmetic and tables need an image. blast_radius needs one function; index_range is LO..=HI.",
        json!({"mode":{"enum":["outlier_callers","arithmetic_anomalies","rom_table_targets","blast_radius"]},"format":text_format(),
            "min_callers":{"type":"integer","minimum":2},"min_majority":{"type":"number","exclusiveMinimum":0.5,"maximum":1},
            "exclude_pointers":{"type":"boolean"},
            "functions":{"type":"array","maxItems":audit::MAX_FUNCTIONS,
                "items":{"type":"string","maxLength":SELECTOR_BYTES,"pattern":NON_BLANK}},
            "max_functions":count(audit::MAX_FUNCTIONS),"max_results":count(audit::MAX_RESULTS),
            "per_function_ticks":{"type":"integer","minimum":1},
            "include_trap_guards":boolean(),"divisions_only":boolean(),
            "max_ticks":{"type":"integer","minimum":1,"maximum":ir_sat::path::Limits::default().max_ticks},
            "max_oob_indices":count(audit::MAX_OOB_INDICES),
            "site":{"type":"string","maxLength":64,"pattern":NON_BLANK,"description":"0xPC[/ctxN] or CTX:PC"},
            "index_range":{"type":"string","maxLength":64,"pattern":NON_BLANK}}), &["mode"])
}

pub(super) fn find_symbols(name: &str) -> Value {
    tool(name, "Match function/object names by case-insensitive substring.",
        json!({"pattern": string(), "json": {"type": "boolean"}}), &["pattern"])
}

pub(super) fn query_function(name: &str) -> Value {
    function_tool(name, "Summarize an indexed function. verbose expands text only. Set",
        "selector", json!({"format": text_format(), "verbose": boolean()}), &[])
}

pub(super) fn query_index(name: &str) -> Value {
    tool(name, "Run an index query. arg: FROM and TO on separate lines for --call-paths; +0x4 for --field-search (width in bits).",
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
    tool(name, "Trace read-to-write dependencies (default: backward, 1 hop).",
        json!({"selector":subject(),"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "direction":{"enum":["backward","forward"]},"effect":{"enum":["decrease","increase","zero","any"]},
            "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":text_format()}), &["selector"])
}

pub(super) fn query_field_accesses(name: &str) -> Value {
    tool(name, "Find field accesses and callers. Use reads_only or writes_only, not both.",
        json!({"selector":subject(),"offset":{"type":"string","pattern":"^[+-]0[xX][0-9a-fA-F]+$"},
            "writes_only":boolean(),"reads_only":boolean(),"format":text_format()}), &["selector"])
}

pub(super) fn query_layout(name: &str) -> Value {
    tool(name, "Show indexed fields and shapes with any trace observations.",
        json!({"selector":subject(),"format":text_format()}), &["selector"])
}

pub(super) fn query_touches(name: &str) -> Value {
    tool(name, "Rank functions reaching all landmarks within hops (default 2). A trace filters entries.",
        json!({"landmarks":{"type":"array","minItems":1,"maxItems":MAX_LANDMARKS,"items":subject()},
            "hops":{"type":"integer","minimum":0,"maximum":MAX_HOPS},"format":text_format()}), &["landmarks"])
}

pub(super) fn open_breakdown(name: &str) -> Value {
    tool(name, "Group open indirect sites by evidence or loss. Use witness_limit or all_witnesses, not both.",
        json!({"format": text_format(), "by_loss": boolean(), "witness_limit": witness_limit(), "all_witnesses": all_witnesses()}), &[])
}

pub(super) fn index_scorecard(name: &str) -> Value {
    tool(name, "Read index totals as JSON.", json!({}), &[])
}

pub(super) fn query_call_sites(name: &str) -> Value {
    function_tool(name, "List direct calls and paired arguments as JSON. Set",
        "target", json!({}), &[])
}

pub(super) fn read_image_bytes(name: &str) -> Value {
    let mut def = tool(name, "Read length bytes at a guest address. Decode words in target byte order.",
        json!({"address": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "addr": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "length": {"type": "integer", "minimum": 1, "maximum": image_bytes::MAX_LENGTH},
            "words": {"type": "string", "enum": ["u32", "u64"]},
            "revision_id": string()}), &["length"]);
    def["inputSchema"]["anyOf"] = json!([{"required": ["address"]}, {"required": ["addr"]}]);
    def
}

pub(super) fn disasm_around_pc(name: &str) -> Value {
    let mut def = tool(name, "Disassemble at 0xPC[/ctxN] or ELF/PE symbol. Defaults: 5 instructions before, 12 after, 512 bytes.",
        json!({
            "address": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "addr": {"anyOf": [string(), {"type": "integer", "minimum": 0}]},
            "symbol": string(),
            "context": {"type": "integer", "minimum": 0, "maximum": 1},
            "before": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_BEFORE},
            "after": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_AFTER},
            "max_bytes": {"type": "integer", "minimum": 1, "maximum": crate::disasm::MAX_BYTES_CAP},
            "include_l0": boolean(),
            "format": text_format(),
            "revision_id": string()
        }), &[]);
    def["inputSchema"]["anyOf"] = json!([{"required": ["address"]}, {"required": ["addr"]}, {"required": ["symbol"]}]);
    def["inputSchema"]["allOf"] = json!([
        {"not": {"required": ["symbol", "address"]}},
        {"not": {"required": ["symbol", "addr"]}}
    ]);
    def
}

pub(super) fn search_image(name: &str) -> Value {
    tool(name, "Search for text, hex bytes or a pointer (default scope: readonly). referenced needs text/bytes and a matching base index.",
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
    tool(name, "Evaluate an image function (default: 100000 steps). buffers: register to byte count or hex. inspect_mem: REG[:LEN].",
        json!({"entry": entry(), "regs": regs(), "buffers": buffers(), "memory": memory(), "alloc": literal(), "free": literal(),
            "max_steps": count(eval::MAX_STEPS), "assume_default_mxcsr": boolean(), "stop_at": literal(),
            "inspect_mem": inspections(), "smt_concretize": string(), "include_initial_data": boolean(),
            "revision_id": string()}), &["entry"])
}

pub(super) fn eval_snapshot(name: &str) -> Value {
    tool(name, "Replay a trace snapshot. entry must match the capture.",
        json!({"snapshot_id": string(), "entry":entry(), "assume_default_mxcsr":boolean(),
            "regs": {"type": "object", "additionalProperties": literal()},
            "max_steps": count(eval::MAX_STEPS), "stop_at": literal(),
            "inspect_mem": {"type": "array", "items": string(), "maxItems": eval::MAX_INSPECTIONS}}), &["snapshot_id"])
}

pub(super) fn eval_call_sites(name: &str) -> Value {
    function_tool(name, "Replay direct calls from a matching index. force bypasses indexed eligibility only. Set",
        "target", json!({"force": boolean(), "max_steps": count(eval::MAX_STEPS),
            "max_total_steps": count(eval::MAX_TOTAL_STEPS), "max_sites": count(eval::MAX_SITES),
            "assume_default_mxcsr": boolean(), "include_initial_data": boolean()}), &[])
}

pub(super) fn decompile_pseudo(name: &str) -> Value {
    let mut def = inspection_tool(name, "Show image pseudocode. Filter by around_pc with radius_blocks or blocks (bb0,bb1). Set",
        json!({"strict": boolean(), "verbose": boolean(), "smt_prune": boolean(),
            "around_pc": {"type": "string"},
            "blocks": {"type": "string"},
            "radius_blocks": {"type": "integer", "minimum": 0},
            "limit_blocks": {"type": "integer", "minimum": 1},
            "revision_id": string()}), &[], true);
    def["inputSchema"]["properties"]["target"]["description"] = json!(format!("{SELECTOR_BYTES} UTF-8 bytes"));
    def
}

pub(super) fn export_ir(name: &str) -> Value {
    inspection_tool(name, "Export L1 JSON from the image. mem2reg implies clean view. Set",
        json!({"revision_id": string()}), &[], true)
}

pub(super) fn slice_function(name: &str) -> Value {
    let mut def = inspection_tool(name, "Trace possible dependencies. Block windows need pseudo format. Set",
        json!({"direction": {"type": "string", "enum": ["backward", "forward"]},
            "seed": {"type": "string", "pattern": NON_BLANK,
                "description": format!("Slice selector (<={SELECTOR_BYTES} UTF-8 bytes): {}", slice_view::SELECTORS)},
            "format": {"type": "string", "enum": ["text", "json", "pseudo"]},
            "strict_flat_memory": boolean(), "full_memory": boolean(),
            "radius_blocks": {"type": "integer", "minimum": 0},
            "limit_blocks": {"type": "integer", "minimum": 1},
            "revision_id": string()}), &["direction", "seed"], true);
    for key in ["target", "selector"] {
        def["inputSchema"]["properties"][key]["description"] = json!(format!("{SELECTOR_BYTES} UTF-8 bytes"));
    }
    def["inputSchema"]["properties"]["seed"]["description"] = json!(format!("{SELECTOR_BYTES} UTF-8 bytes: {}", slice_view::SELECTORS));
    def
}

pub(super) fn specialize_function(name: &str) -> Value {
    inspection_tool(name, "Specialize with register bindings. inline_leaves needs closed_image. Set",
        json!({"regs": {"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": literal()},
            "format": ir_format(), "include_initial_data": boolean(), "verbose": boolean(), "strict": boolean(),
            "closed_image": boolean(), "inline_leaves": boolean(), "saturate": boolean(), "probe": boolean(), "smt_prune": boolean(),
            "revision_id": string()}), &[], false)
}

pub(super) fn opt_ir(name: &str) -> Value {
    tool(name, "Optimize inline L1 with selected passes (default: none). validate checks each pass.",
        json!({"ir": inline_ir(), "specialize": boolean(), "simplify": boolean(), "cse": boolean(), "saturate": boolean(), "probe": boolean(), "smt_prune": boolean(), "validate": boolean(),
            "format": ir_format()}), &["ir"])
}

pub(super) fn eval_ir(name: &str) -> Value {
    tool(name, "Run inline L1 with args and optional abi, or set entry for image replay with numeric input IDs.",
        json!({"ir": inline_ir(), "abi": abi_schema(), "args": regs(), "regs": regs(), "buffers": buffers(),
            "entry": literal(), "inputs": {"type": "object", "propertyNames": {"pattern": "^[0-9]+$"}, "additionalProperties": literal()}, "include_initial_data": boolean(), "assume_default_mxcsr": boolean(),
            "inspect_mem": inspections(), "max_steps": count(eval::MAX_STEPS), "format": text_format()}), &["ir"])
}

pub(super) fn learn_machine(name: &str) -> Value {
    let lit = json!({"$ref": "#/$defs/l"});
    let reg_map = json!({"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": lit});
    let mut def = tool(name, "Learn a state machine from the image. Set entry, handlers or table; widths in bits.",
        json!({"contract": learn_schema(&lit, &reg_map), "assume_default_mxcsr": boolean(),
            "include_initial_data": boolean(), "format": text_format()}), &["contract"]);
    def["inputSchema"]["$defs"] = json!({
        "l": literal(),
        "o": {"anyOf": [{"type": "string"}, {"type": "integer"}]},
        "w": {"type": "integer", "minimum": 1, "maximum": 64},
        "r": {"enum": [8, 16, 32, 64]}
    });
    def
}

pub(super) fn challenge_observation(name: &str) -> Value {
    proof_tool(name, "Test a claim (e.g. rax<=31) or recorded observation at a PC. Set",
        json!({
            "observation": observation_schema(),
            "require_reachable": boolean(), "format": text_format(), "ram": boolean(), "private_stack": boolean(),
            "assume_aligned_loads": boolean(), "assume_default_mxcsr": boolean(),
        }), &["observation"])
}

pub(super) fn explain_why(name: &str) -> Value {
    let mut definition = function_tool(name, "Explain a proof or binding. indirect_site requires --index and site. Unless using an indirect site PC alone, set",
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
    let mut check = proof_tool(name, &format!("{description} Set ir or"),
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
        check["inputSchema"]["properties"]["use_caller_ranges"] = json!({"type":"boolean"});
    }
    if matches!(kind, CheckKind::Reach) {
        check["inputSchema"]["properties"]["emit_seed"] = json!({"type":"boolean"});
    } else if !matches!(kind, CheckKind::Sink) {
        check["inputSchema"]["properties"]["block"] = string();
    }
    if matches!(kind, CheckKind::Reach | CheckKind::Bounds | CheckKind::Assert) {
        check["inputSchema"]["properties"]["synthesize"] = json!({"type":"boolean"});
    }
    check
}

pub(super) fn scaffold_machine(name: &str) -> Value {
    let selector = subject();
    let mut definition = tool(name,
        "Draft a learn_machine contract from indexed bodies.",
        json!({"entry":selector,"handlers":{"type":"array","minItems":1,"maxItems":learn::MAX_HANDLERS,"items":selector},
            "format":{"const":"json"}}), &[]);
    definition["inputSchema"]["oneOf"] = json!([{"required":["entry"]},{"required":["handlers"]}]);
    definition
}

pub(super) fn concolic_explore(name: &str) -> Value {
    let mut def = tool(name,
        "Explore paths, indirect targets and traps concretely with sat-smt bitvectors. Set ir or entry/target.",
        json!({
            "ir": inline_ir(),
            "entry": entry(),
            "target": entry(),
            "sym_regs": {"type": "array", "maxItems": crate::concolic::MAX_SYM_REGS, "items": string()},
            "sym_ram": {"type": "array", "maxItems": crate::concolic::MAX_SYM_RAM_REGIONS, "items": string(),
                "description": "ADDR:LEN hexadecimal address and byte length."},
            "regs": regs(),
            "memory": memory(),
            "reach": string(),
            "sink": {"type": "string", "enum": ["trap"]},
            "inline_depth": {"type": "integer", "minimum": 0, "maximum": crate::concolic::MAX_INLINE_DEPTH},
            "max_runs": count(crate::concolic::MAX_RUNS),
            "max_steps": count(crate::concolic::MAX_STEPS),
            "max_ticks": {"type": "integer", "minimum": 1, "maximum": crate::concolic::MAX_TICKS},
            "max_gates": count(crate::concolic::MAX_GATES),
            "indirect_targets": {"type": "integer", "minimum": 0, "maximum": crate::concolic::MAX_INDIRECT_TARGETS},
            "assume_default_mxcsr": boolean(),
            "include_initial_data": boolean(),
            "format": text_format(),
        }),
        &[]);
    def["inputSchema"]["oneOf"] = json!([{"required": ["ir"]}, {"required": ["entry"]}, {"required": ["target"]}]);
    def["inputSchema"]["allOf"] = json!([{"not": {"required": ["reach", "sink"]}}]);
    def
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
    let width = json!({"$ref": "#/$defs/w"});
    let coordinates = json!({
        "address": literal, "register": literal, "reg": literal, "width": width,
        "offset": {"$ref": "#/$defs/o"},
    });
    let mut state = object(coordinates, &["width"]);
    let ram_width = json!({"$ref": "#/$defs/r"});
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
        "max_states":{"type":"integer","minimum":1,"maximum":learn::MAX_STATES},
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
    let params = json!({"type":"object","minProperties":1,"additionalProperties":string()});
    let hint = json!({"name":string(),"type_hint":string(),"enum_ref":string()});
    let mut local = hint.clone();
    local["comment"] = string();
    local["body_id"] = json!({"type":"string","pattern":"^[0-9a-fA-F]+$"});
    let coord = json!({"type":"integer","minimum":0,"maximum":u32::MAX});
    local["anchor"] = json!({"oneOf":[
        {"type":"object","additionalProperties":false,"required":["kind","entry_sp_offset","width_bits"],
            "properties":{"kind":{"const":"frame"},"entry_sp_offset":{"type":"integer"},"scope_end_offset":{"type":"integer"},
                "width_bits":{"type":"integer","minimum":8,"maximum":65528,"multipleOf":8}}},
        {"type":"object","additionalProperties":false,"required":["kind","reg"],
            "properties":{"kind":{"const":"abi-param"},"reg":string()}},
        {"type":"object","additionalProperties":false,
            "required":["kind","window_pc","window_ctx","local_site","phase","op_ordinal","width_bits"],
            "properties":{"kind":{"const":"machine-origin"},"window_pc":{"type":"integer","minimum":0,"maximum":u64::MAX},
                "window_ctx":coord,"local_site":coord,"phase":coord,"op_ordinal":coord,"width_bits":count(u16::MAX)}}
    ]});
    tool(name, "Set function parameters/locals/return_hint or global type_hint. Default provenance: agent.",
        json!({"kind":{"type":"string","enum":["function","global"]},"target":string(),
            "name":string(),"comment":string(),"param_names":params,"param_types":params,"type_hint":string(),
            "return_hint":{"type":"object","minProperties":1,"properties":hint,"additionalProperties":false},
            "locals":{"type":"array","minItems":1,"items":{"type":"object","properties":local,
                "required":["anchor","name"],"additionalProperties":false}},
            "provenance":provenance()}), &["kind", "target"])
}

pub(super) fn define_struct(name: &str) -> Value {
    tool(name, "Define or replace a display structure. Offsets and size are bytes; widths are bits. Default provenance: agent.",
        json!({"name": string(), "size": {"type": "integer", "minimum": 1}, "fields": {"type": "array", "items": {
            "type": "object", "additionalProperties": false, "required": ["offset", "width", "name"],
            "properties": {"offset": {"type": "integer"}, "width": {"type": "integer", "minimum": 8, "maximum": 65528, "multipleOf": 8},
                "name": string(), "type_hint": string(), "comment": string()}
        }}, "provenance": provenance()}), &["name", "fields"])
}

pub(super) fn add_site_note(name: &str) -> Value {
    tool(name, "Update a note at 0xPC[/ctxN]. Supply a comment, decoded string or hex bytes. New evaluated data replaces prior evaluated data.",
        json!({"function": string(), "pc": string(), "comment": string(), "decoded_string": string(),
            "evaluated_bytes_hex": string(), "provenance": provenance()}), &["function", "pc"])
}

pub(super) fn workspace_status(name: &str) -> Value {
    tool(name, "Read the on-disk overlay revision, counts and undo depth without reloading.",
        json!({}), &[])
}

pub(super) fn workspace_undo(name: &str) -> Value {
    tool(name, "Undo the latest presentation transaction on disk and reload it. expected_revision defaults to the session revision.",
        json!({"expected_revision": {"type": "integer", "minimum": 0}}), &[])
}

pub(super) fn workspace_reload(name: &str) -> Value {
    tool(name, "Reload overlay and hypotheses from disk, rejecting older revisions. The index stays fixed.",
        json!({}), &[])
}

pub(super) fn workspace_refresh(name: &str) -> Value {
    tool(name, "Check build metadata and accepted premises. Report rebuild needs without rebuilding or reloading the index.",
        json!({}), &[])
}

pub(super) fn workspace_premise_accept(name: &str) -> Value {
    tool(name, "Accept a workspace-wide default_mxcsr proposal on disk. A change requires a rebuild.",
        json!({"proposal_id": string()}), &["proposal_id"])
}

pub(super) fn workspace_premise_revoke(name: &str) -> Value {
    tool(name, "Revoke default_mxcsr on disk. A change requires a rebuild.",
        json!({"premise": string()}), &["premise"])
}

pub(super) fn assumption_add(name: &str) -> Value {
    tool(name, "Add or replace a proposal by id without accepting it. Omit entry for workspace scope. Default provenance: agent.",
        json!({
            "id": string(),
            "statement": string(),
            "entry": string(),
            "rationale": string(),
            "provenance": {"type": "string", "enum": ["analyst", "agent", "imported", "observed-hypothesis"]},
        }),
        &["id", "statement"])
}

pub(super) fn assumption_list(name: &str) -> Value {
    tool(name, "List proposals from assumptions.jsonl, not the accepted premise set.",
        json!({}), &[])
}

pub(super) fn overlay_apply_batch(name: &str) -> Value {
    tool(name, "Apply overlay edits atomically. Use an op per item, e.g. {\"op\":\"delete-struct\",\"name\":\"Old\"}. Defaults: session revision, fail on conflict. dry_run previews without committing.",
        json!({
            "ops": {"type": "array", "minItems": 1, "maxItems": 4096, "items": {"type": "object"}},
            "policy": {"type": "string", "enum": ["fail", "skip", "merge", "replace"]},
            "expected_revision": {"type": "integer", "minimum": 0},
            "dry_run": {"type": "boolean"},
        }),
        &["ops"])
}

fn strings(max: usize) -> Value { json!({"type":"array","maxItems":max,"items":{"type":"string"}}) }

pub(super) fn runtime_args() -> Value {
    json!({"type":"array","maxItems":MAX_ARGUMENTS,"items":{"type":"string"}})
}

fn observation_properties() -> Value {
    json!({"plan_open":{"type":"boolean"},"plan_all":{"type":"boolean"},
        "probes":strings(MAX_PROBES),"watches":strings(MAX_PROBES),"max_events":count(MAX_EVENTS),"timeout_ms":count(MAX_TIMEOUT_MS)})
}

fn plan_exclusion() -> Value {
    json!([{"not":{"required":["plan_open","plan_all"],"properties":{"plan_open":{"const":true},"plan_all":{"const":true}}}}])
}

pub(super) fn runtime_plan_probes(name: &str) -> Value {
    tool(name, "Plan up to 256 probes from the index without executing code. open_only excludes corroborated sites.",
        json!({"target":{"type":"string"},"open_only":{"type":"boolean"},"include_global_writes":{"type":"boolean"},
            "max_probes":count(MAX_PROBES)}), &[])
}

pub(super) fn runtime_probe(name: &str) -> Value {
    let mut probe = observation_properties();
    probe["args"] = runtime_args();
    let mut definition = tool(name, "Run ELF probes (exec:NAME, call:PC, transfer:PC) or watches (ADDR:LEN[:w|rw]). Plans need --index. Default 5000 ms.", probe, &[]);
    definition["inputSchema"]["allOf"] = plan_exclusion();
    definition
}

pub(super) fn runtime_diff_exec(name: &str) -> Value {
    let mut definition = tool(name, "Compare ELF and IR at return. 64 spans total; max_steps limits IR. chase_depth follows rdi links.",
        json!({"symbol":{"type":"string"},"entry":{"type":"string","description":"Link-time hex or static@HEX with load base."},
            "mem_span":{"type":"array","maxItems":MAX_SPANS,"items":{"type":"string"},"description":"REG[+OFFSET]:BYTES, e.g. rdi:16"},
            "mem_abs":{"type":"array","maxItems":MAX_SPANS,"items":{"type":"string"},"description":"Runtime 0xADDR:BYTES or SYMBOL:BYTES"},
            "stack_bytes":count(MAX_STACK_BYTES),
            "max_steps":count(MAX_STEPS),"timeout_ms":count(MAX_TIMEOUT_MS),"chase_depth":count(MAX_CHASE_DEPTH),"args":runtime_args()}), &[]);
    definition["inputSchema"]["oneOf"] = json!([{"required":["symbol"]},{"required":["entry"]}]);
    definition
}

pub(super) fn runtime_diverge(name: &str) -> Value {
    let mut observe = observation_properties();
    let args = runtime_args();
    observe["run_a"] = args.clone();
    observe["run_b"] = args;
    let mut definition = tool(name, "Compare two ELF runs. Supply probes, watches or a nonempty index plan.", observe, &["run_a", "run_b"]);
    definition["inputSchema"]["allOf"] = plan_exclusion();
    definition
}

pub(super) fn proof_lemma(name: &str) -> Value {
    tool(name, "Check typed equations. Supply at least one lemma with name, lhs and rhs.",
        json!({"axioms":{"type":"array","items":{"type":"object"}},"lemmas":{"type":"array","items":{"type":"object"}}}),
        &["lemmas"])
}

pub(super) fn proof_propose(name: &str) -> Value {
    tool(name, "Validate untrusted v2 evidence or candidate_spec_ir.",
        json!({"format":{"const":"custom-ir-proof-propose-v2"},"epistemic_status":{"const":"untrusted_proposal"},
            "candidate_spec_ir":{"type":["string","null"]},"label":{"type":["string","null"]},
            "image":{"type":["object","null"]},"session":{"type":["integer","null"]},"branch":{"type":["integer","null"]},
            "ancestry":{"type":"array"},"interval":{"type":["object","null"]},"dispatches":{"type":"array"},
            "excluded":{"type":"array"},"completeness":{"type":["object","null"]},"seed":{"type":["object","null"]}}),
        &["format"])
}

pub(super) fn export_lean(name: &str) -> Value {
    let mut def = tool(name, "Emit Lean 4 definitions, not proofs. Add right_symbol or right_entry for a second function.",
        json!({
            "symbol": string(),
            "entry": string(),
            "name": string(),
            "right_symbol": string(),
            "right_entry": string(),
            "right_name": string(),
            "view": {"type": "string", "enum": ["canonical", "clean"]},
            "mem2reg": boolean(),
            "assume_default_mxcsr": boolean(),
            "with_semantics": boolean(),
            "revision_id": string(),
        }), &[]);
    def["inputSchema"]["oneOf"] = json!([{"required": ["symbol"]}, {"required": ["entry"]}]);
    def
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
            "format": {"type": "string", "enum": ["json"]},
        }
    });
    tool(name, "Compare image functions. revision_id patches only the right side.",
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
    tool(name, "Patch disjoint equal-length spans in memory (64 KiB total). name requires persistence.",
        json!({"edits": {"type": "array", "minItems": 1, "maxItems": 4096, "items": patch_edit_schema()}, "name": patch_name, "overwrite": boolean()}),
        &["edits"])
}

pub(super) fn patch_apply_inline(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Add disjoint edits to base_revision_id (default base). name requires persistence.",
        json!({"base_revision_id": string(), "edits": {"type": "array", "minItems": 1, "maxItems": 4096, "items": patch_edit_schema()}, "name": patch_name, "overwrite": boolean()}),
        &["edits"])
}

pub(super) fn patch_load(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Load workspace patches/<name>.json.",
        json!({"name": patch_name}),
        &["name"])
}

pub(super) fn patch_export(name: &str) -> Value {
    let patch_name = json!({"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"});
    tool(name, "Save patches/<name>.json if writable; overwrite allows replacement.",
        json!({"revision_id": string(), "name": patch_name, "overwrite": boolean()}),
        &["revision_id", "name"])
}

pub(super) fn patch_list(name: &str) -> Value {
    tool(name, "List revisions, limits, write permission and skipped files.", json!({}), &[])
}

pub(super) fn patch_inspect(name: &str) -> Value {
    tool(name, "Diff against compare_revision_id (default base); show edits and symbols.",
        json!({"revision_id": string(), "compare_revision_id": string()}),
        &["revision_id"])
}

pub(super) fn patch_impact(name: &str) -> Value {
    tool(name, "Impact pages default to largest section. Join chunk strings via next_chunk_offset; parse page, follow next_member_offset then next_offset.",
        json!({"revision_id": string(), "section": string(), "offset":{"type":"integer","minimum":0},
            "limit":count(super::patch::MAX_IMPACT_ROWS), "member_offset":{"type":"integer","minimum":0},
            "member_limit":count(super::patch::MAX_IMPACT_ROWS), "chunk_offset":{"type":"integer","minimum":0}}), &["revision_id"])
}

pub(super) fn patch_drop(name: &str) -> Value {
    tool(name, "Drop from memory by full revision ID; keep saved files.",
        json!({"revision_id": string()}),
        &["revision_id"])
}

pub(super) fn runtime_session_start(name: &str) -> Value {
    let nonempty = || json!({"type": "string", "minLength": 1});
    let rtc = crate::runtime::RTC_EPOCH_RANGE;
    let mut def = tool(name, "Max 4 sessions. Linux: args. GBA: max_steps, boot_frames, rtc_epoch (UTC s + frame/60), state_path, save_path, keys or keys_file; omit max_events. GDB: loopback HOST:PORT.",
        json!({"backend":{"type":"string","enum":["linux","gba","gdb"]},"args":runtime_args(),"max_events":count(MAX_EVENTS),"max_steps":count(MAX_STEPS),"boot_frames":{"type":"integer","minimum":0,"maximum":108000},"rtc_epoch":{"type":"integer","minimum":rtc.start(),"maximum":rtc.end()},"state_path":nonempty(),"save_path":nonempty(),"keys":nonempty(),"keys_file":nonempty(),"timeout_ms":count(60000),"gdb_endpoint":string(),"runtime_base":string(),"allow_unverified":{"type":"boolean"},"revision_id":string()}),
        &[]);
    def["inputSchema"]["allOf"] = json!([
        {"not": {"required": ["keys", "keys_file"]}},
        {"if": {"properties": {"backend": {"const": "linux"}}, "required": ["backend"]}, "then": {"properties": {"timeout_ms": {"maximum": MAX_TIMEOUT_MS}}, "not": {"anyOf": [{"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}, {"required": ["rtc_epoch"]}, {"required": ["state_path"]}, {"required": ["save_path"]}, {"required": ["keys"]}, {"required": ["keys_file"]}]}}},
        {"if": {"properties": {"backend": {"const": "gba"}}, "required": ["backend"]}, "then": {"not": {"anyOf": [{"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}]}}},
        {"if": {"anyOf": [{"properties": {"backend": {"const": "gdb"}}, "required": ["backend"]}, {"required": ["gdb_endpoint"]}, {"required": ["runtime_base"]}, {"required": ["allow_unverified"]}, {"required": ["revision_id"]}]}, "then": {"properties": {"timeout_ms": {"minimum": 100}, "args": {"maxItems": 0}}, "not": {"anyOf": [{"required": ["max_steps"]}, {"required": ["boot_frames"]}, {"required": ["rtc_epoch"]}, {"required": ["state_path"]}, {"required": ["save_path"]}, {"required": ["keys"]}, {"required": ["keys_file"]}]}, "required": ["gdb_endpoint"]}}
    ]);
    def
}

pub(super) fn runtime_session_inspect(name: &str) -> Value {
    let mem_item = json!({"anyOf": [
        {"type": "string", "description": "ADDR:BYTES"},
        {"type": "object", "additionalProperties": false, "required": ["addr", "len"],
         "properties": {"addr": string(), "len": {"type": "integer", "minimum": 1, "maximum": 65536}}}
    ]});
    tool(name, "Snapshot registers and runtime memory. Request objects/events explicitly.",
        json!({"session_id":{"type":"integer","minimum":1},"registers":strings(64),"memory":{"type":"array","maxItems":64,"items":mem_item},"include_objects":{"type":"boolean"},"include_events":{"type":"boolean"}}),
        &["session_id"])
}

pub(super) fn runtime_session_control(name: &str) -> Value {
    let mut def = tool(name, "Control a session. Writes and apply_revision mutate the target. from_observed permits overwriting unexpected bytes.",
        json!({
            "session_id": {"type": "integer", "minimum": 1},
            "action": {"type": "string", "enum": ["install_probe", "install_transfer_probe", "install_watch", "remove_probe", "step", "continue_to_pc", "continue_to_return", "continue_to_exit", "checkpoint", "restore", "release_checkpoint", "set_keys", "write_memory", "write_regs", "diff_live", "apply_revision", "list_threads", "select_thread", "interrupt"]},
            "addr": {"type": "string", "description": "Decimal or 0x hex. Module PC; runtime for watch/write."},
            "context": {"type": "integer", "minimum": 0, "maximum": 1},
            "kind": {"type": "string", "enum": ["indirect_call", "indirect_jump", "direct_call"]},
            "regs": strings(64),
            "mode": {"type": "string", "enum": ["stream", "record", "break", "stop"], "description": "install_probe only; default stream."},
            "len": {"type": "integer", "minimum": 1, "maximum": 65536},
            "access": {"type": "string", "enum": ["r", "read", "w", "write", "rw", "read_write"]},
            "probe_id": {"type": "integer", "minimum": 1},
            "steps": count(MAX_STEPS),
            "sentinel_lr": string(),
            "checkpoint_id": {"type": "integer", "minimum": 1},
            "mask": string(),
            "hex": string(),
            "registers": {"type": "object", "additionalProperties": string(), "description": "Name -> decimal or 0x-hex."},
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
        {"if": {"properties": {"action": {"const": "install_watch"}}}, "then": {"required": ["addr", "len"], "not": {"required": ["mode"]}}},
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
    tool(name, "Close and discard the journal. Check reaped and detach_ok.",
        json!({"session_id":{"type":"integer","minimum":1}}),
        &["session_id"])
}

pub(super) fn runtime_session_extract_observations(name: &str) -> Value {
    tool(name, "Extract untrusted v2 evidence for (after, through] on a branch. Seed: snapshot_id and entry.",
        json!({"session_id":count(u64::MAX),"label":string(),"branch":count(u64::MAX),"after":count(u64::MAX),
            "through":count(u64::MAX),"snapshot_id":count(u64::MAX),"entry":{"type":"object","additionalProperties":false,
                "properties":{"context":{"type":"integer","minimum":0,"maximum":u32::MAX},"addr":string()},"required":["context","addr"]}}),
        &["session_id"])
}
