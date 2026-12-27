//! Compact MCP input schemas for the 12-tool surface.
use serde_json::{Value, json};
use crate::{eval, image_bytes::{self, SELECTOR_BYTES}, inspect::slice_view, standalone};
use crate::check::{DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH};
use super::query::{MAX_HOPS, MAX_LANDMARKS, all_query_options};
use super::registry::{self, Metadata, StartupCapabilities};

const NON_BLANK: &str = r"[^\u0009-\u000D\u0020\u0085\u00A0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]";

fn tool(name: &str, description: &str, properties: Value, required: &[&str]) -> Value {
    json!({"name": name, "description": description, "inputSchema": {
        "type": "object", "properties": properties, "required": required, "additionalProperties": false
    }})
}

fn s() -> Value { json!({"type": "string"}) }
fn b() -> Value { json!({"type": "boolean"}) }
fn fmt() -> Value { json!({"type": "string", "enum": ["text", "json"]}) }
fn u(min: u64) -> Value { json!({"type": "integer", "minimum": min}) }
fn cnt(max: impl serde::Serialize) -> Value { json!({"type": "integer", "minimum": 1, "maximum": max}) }
fn lit() -> Value { json!({"anyOf": [s(), u(0)]}) }
fn sel() -> Value { json!({"type": "string", "pattern": NON_BLANK}) }
fn sel_len() -> Value { json!({"type": "string", "maxLength": SELECTOR_BYTES, "pattern": NON_BLANK}) }

pub(super) fn tools(startup: &StartupCapabilities) -> Value {
    let tools: Vec<_> = registry::specs().iter().filter(|spec| spec.visible(startup)).map(|spec| {
        let mut t = (spec.schema)();
        if spec.metadata != Metadata::None {
            t["inputSchema"]["properties"]["include_contracts"] = b();
        }
        t
    }).collect();
    json!({"tools": tools})
}

pub(super) fn find_symbols(name: &str) -> Value {
    tool(name, "Match indexed function/object names (case-insensitive substring).",
        json!({"pattern": s(), "json": b()}), &["pattern"])
}

pub(super) fn query_index(name: &str) -> Value {
    let opts: Vec<&str> = all_query_options();
    tool(name, "Query startup --index (function, call_sites, stats, scorecard, open_breakdown, field_deps, field_accesses, layout, touches, or --* flag).",
        json!({
            "option": {"type": "string", "enum": opts},
            "selector": sel(), "target": sel(), "arg": s(),
            "landmarks": {"type": "array", "minItems": 1, "maxItems": MAX_LANDMARKS, "items": sel_len()},
            "offset": s(), "slot": s(), "vptr": s(), "width": u(1),
            "evidence": {"enum": ["all", "sites", "shapes"]},
            "limit": u(0), "result_offset": u(0), "witness_limit": u(0), "all_witnesses": b(),
            "by_loss": b(), "include_local": b(), "open_only": b(), "exact_only": b(), "preview": b(),
            "max_depth": u(0), "include_possible": b(), "selector_breakdown": b(),
            "reads_only": b(), "writes_only": b(),
            "direction": {"enum": ["backward", "forward"]},
            "effect": {"enum": ["decrease", "increase", "zero", "any"]},
            "hops": {"type": "integer", "minimum": 0, "maximum": MAX_HOPS},
            "top_globals": u(0), "verbose": b(), "format": fmt()
        }), &["option"])
}

pub(super) fn disasm(name: &str) -> Value {
    let mut def = tool(name, "Disassemble at 0xPC[/ctxN] or ELF/PE symbol.",
        json!({
            "address": lit(), "addr": lit(), "symbol": s(),
            "context": {"type": "integer", "minimum": 0, "maximum": 1},
            "before": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_BEFORE},
            "after": {"type": "integer", "minimum": 0, "maximum": crate::disasm::MAX_AFTER},
            "max_bytes": cnt(crate::disasm::MAX_BYTES_CAP),
            "include_l0": b(), "format": fmt(), "revision_id": s()
        }), &[]);
    def["inputSchema"]["anyOf"] = json!([{"required": ["address"]}, {"required": ["addr"]}, {"required": ["symbol"]}]);
    def
}

pub(super) fn read_image(name: &str) -> Value {
    tool(name, "Read guest bytes (length + address/addr) or search text/bytes/pointer.",
        json!({
            "mode": {"enum": ["bytes", "search"]},
            "address": lit(), "addr": lit(),
            "length": cnt(image_bytes::MAX_LENGTH),
            "words": {"enum": ["u32", "u64"]},
            "text": s(), "bytes": s(), "pointer": lit(),
            "encoding": {"enum": ["all", "utf8", "utf16le", "utf16be"]},
            "ignore_case": b(), "scope": {"enum": ["readonly", "initial"]},
            "referenced": b(), "limit": u(0), "result_offset": u(0),
            "format": fmt(), "revision_id": s()
        }), &[])
}

pub(super) fn inspect(name: &str) -> Value {
    let max_fn = ir_analysis::discover::Limits::default().max_functions;
    let mut def = tool(name, "Inspect a guest function as pseudo (default), ir (L1 JSON), or cfg (block/edge summary). Set target or selector.",
        json!({
            "target": sel(), "selector": sel(),
            "format": {"enum": ["pseudo", "ir", "cfg"]},
            "view": {"enum": ["canonical", "guided", "clean"]},
            "mem2reg": b(), "strict": b(), "verbose": b(), "smt_prune": b(),
            "around_pc": s(), "blocks": s(), "radius_blocks": u(0), "limit_blocks": u(1),
            "max_functions": cnt(max_fn), "root_only": b(),
            "assume_default_mxcsr": b(), "assume_aligned_loads": b(),
            "revision_id": s(), "options": {"type": "object"}
        }), &[]);
    def["inputSchema"]["oneOf"] = json!([{"required": ["target"]}, {"required": ["selector"]}]);
    def
}

pub(super) fn explain_why(name: &str) -> Value {
    let mut def = tool(name, "Explain a proof, binding, or indirect site (indirect_site needs --index and site).",
        json!({
            "target": sel(), "selector": sel(),
            "kind": {"enum": ["guarded_return", "guarded-return", "l3_projection", "l3-projection",
                "smt_proof", "smt-proof", "smt-prune", "indirect_site", "indirect-site"]},
            "site": s(), "value": s(), "format": fmt(),
            "ram": b(), "private_stack": b(), "synthesize": b(), "verify": b(),
            "assume_aligned_loads": b(), "assume_default_mxcsr": b(),
            "options": {"type": "object"}
        }), &["kind"]);
    def["inputSchema"]["oneOf"] = json!([
        {"required": ["target"]},
        {"required": ["selector"]},
        {"required": ["site"], "properties": {"kind": {"enum": ["indirect_site", "indirect-site"]}},
            "not": {"anyOf": [{"required": ["target"]}, {"required": ["selector"]}]}}
    ]);
    def
}

pub(super) fn slice(name: &str) -> Value {
    let max_fn = ir_analysis::discover::Limits::default().max_functions;
    let mut def = tool(name, &format!("Trace backward/forward dependencies. Seed: {}", slice_view::SELECTORS),
        json!({
            "target": sel(), "selector": sel(),
            "direction": {"enum": ["backward", "forward"]},
            "seed": sel(), "format": {"enum": ["text", "json", "pseudo"]},
            "strict_flat_memory": b(), "full_memory": b(),
            "radius_blocks": u(0), "limit_blocks": u(1),
            "max_functions": cnt(max_fn), "root_only": b(),
            "view": {"enum": ["canonical", "guided", "clean"]}, "mem2reg": b(),
            "assume_default_mxcsr": b(), "assume_aligned_loads": b(),
            "revision_id": s(), "options": {"type": "object"}
        }), &["direction", "seed"]);
    def["inputSchema"]["oneOf"] = json!([{"required": ["target"]}, {"required": ["selector"]}]);
    def
}

pub(super) fn annotate(name: &str) -> Value {
    tool(name, "Atomic overlay edits & assumptions (rename, define_struct, note, batch, assumption_add, assumption_list, status, undo).",
        json!({
            "action": {"enum": ["rename", "define_struct", "note", "batch", "assumption_add", "assumption_list", "status", "undo"]},
            "kind": {"enum": ["function", "global"]},
            "target": s(), "function": s(), "pc": s(), "name": s(),
            "comment": s(), "type_hint": s(),
            "param_names": {"type": "object", "additionalProperties": s()},
            "param_types": {"type": "object", "additionalProperties": s()},
            "return_hint": {"type": "object"},
            "locals": {"type": "array", "items": {"type": "object"}},
            "size": u(1), "fields": {"type": "array", "items": {"type": "object"}},
            "decoded_string": s(), "evaluated_bytes_hex": s(),
            "ops": {"type": "array", "minItems": 1, "maxItems": 4096, "items": {"type": "object"}},
            "policy": {"enum": ["fail", "skip", "merge", "replace"]},
            "expected_revision": u(0), "dry_run": b(),
            "id": s(), "statement": s(), "entry": s(), "rationale": s(),
            "provenance": {"enum": ["analyst", "agent", "evaluated-constant", "rtti", "debug-info", "imported", "observed-hypothesis"]}
        }), &["action"])
}

pub(super) fn eval(name: &str) -> Value {
    tool(name, "Evaluate a bound image function (default 100000 steps). memory: ADDR=HEX (<=1 MiB total).",
        json!({
            "entry": lit(),
            "regs": {"type": "object", "maxProperties": eval::MAX_REGS, "additionalProperties": lit()},
            "buffers": {"type": "object", "maxProperties": eval::MAX_BUFFERS},
            "memory": {"type": "array", "maxItems": eval::MAX_MEMORY_REGIONS, "items": s()},
            "alloc": lit(), "free": lit(),
            "max_steps": cnt(eval::MAX_STEPS),
            "assume_default_mxcsr": b(), "stop_at": lit(),
            "inspect_mem": {"type": "array", "items": s(), "maxItems": eval::MAX_INSPECTIONS},
            "smt_concretize": s(), "include_initial_data": b(), "revision_id": s()
        }), &["entry"])
}

pub(super) fn compare(name: &str) -> Value {
    let ir = json!({"type": "string", "minLength": 1, "maxLength": standalone::MAX_INLINE_IR_BYTES});
    let side = json!({
        "type": "object", "additionalProperties": false,
        "properties": {"mode": {"enum": ["arm", "thumb"]}, "symbol": s(), "entry": s()},
        "oneOf": [{"required": ["symbol"]}, {"required": ["entry"]}]
    });
    tool(name, "Compare inline L1 IR (left_ir/right_ir) or bound image functions (left/right; revision_id patches right).",
        json!({
            "left_ir": ir, "right_ir": ir,
            "left": side, "right": side, "revision_id": s(),
            "observe": {"enum": ["return", "events", "ram"]},
            "registers": {"type": "array", "items": s(), "maxItems": 64},
            "zero_extend": {"type": "array", "items": s(), "maxItems": 64},
            "private_stack": s(), "left_table": s(), "right_table": s(),
            "assert": s(), "bounds": s(), "reach": s(),
            "max_blocks": cnt(256), "canonical_inputs": b(),
            "assume_default_mxcsr": b(), "check_callee_saved": b(),
            "format": fmt(), "options": {"type": "object"}
        }), &[])
}

pub(super) fn check(name: &str) -> Value {
    let limits = ir_sat::path::Limits::default();
    tool(name, "Check reach, bounds, assert, depends_on, sink (image or inline ir), or isa_safety (x86-64 image only).",
        json!({
            "kind": {"enum": ["reach", "bounds", "assert", "depends_on", "sink", "isa_safety"]},
            "target": sel(), "selector": sel(),
            "ir": {"type": "string", "minLength": 1, "maxLength": standalone::MAX_INLINE_IR_BYTES},
            "query": s(), "block": s(),
            "emit_seed": b(), "use_caller_ranges": b(),
            "max_steps": cnt(DEFAULT_REPLAY_STEPS),
            "max_blocks": cnt(limits.max_blocks), "max_ops": cnt(limits.max_ops),
            "max_gates": cnt(limits.max_gates), "max_calls": cnt(limits.max_calls),
            "max_ticks": cnt(limits.max_ticks), "max_table_bytes": cnt(limits.max_table_cells),
            "inline_depth": {"type": "integer", "minimum": 0, "maximum": MAX_INLINE_DEPTH},
            "format": fmt(), "require_reachable": b(), "synthesize": b(),
            "private_stack": b(), "ram": b(),
            "assume_aligned_loads": b(), "assume_default_mxcsr": b(),
            "revision_id": s(), "emit_ir": b(), "options": {"type": "object"}
        }), &["kind"])
}

pub(super) fn patch(name: &str) -> Value {
    tool(name, "Manage in-memory image patches (max 16 revisions, 64 KiB each; disjoint equal-length edits).",
        json!({
            "action": {"enum": ["create", "list", "inspect", "impact", "drop"]},
            "edits": {"type": "array", "minItems": 1, "maxItems": 4096, "items": {
                "type": "object", "additionalProperties": false,
                "required": ["addr", "original_hex", "replacement_hex"],
                "properties": {"addr": s(), "original_hex": s(), "replacement_hex": s(), "label": s()}
            }},
            "base_revision_id": s(), "revision_id": s(), "compare_revision_id": s(),
            "name": {"type": "string", "minLength": 1, "maxLength": 64, "pattern": "^[A-Za-z0-9._-]+$"},
            "overwrite": b(), "section": s(), "offset": u(0),
            "limit": cnt(super::patch::MAX_IMPACT_ROWS), "member_offset": u(0),
            "member_limit": cnt(super::patch::MAX_IMPACT_ROWS), "chunk_offset": u(0)
        }), &["action"])
}
