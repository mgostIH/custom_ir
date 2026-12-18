use std::io::Write;

use serde_json::{Value, json};

use crate::{format::Format, runtime::{self, DiffArgs, DivergeArgs, LiveImage, MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_CHASE_DEPTH, MAX_EVENTS, MAX_PROBES, MAX_SPANS, MAX_STACK_BYTES, MAX_STEPS, MAX_TIMEOUT_MS, PlanArgs, ProbeArgs}};
use super::{ToolContext, ToolResult, invalid, parse, schema::tool};

pub(super) fn tools(indexed: bool, live: bool) -> Vec<Value> {
    let mut list = Vec::new();
    let limit = |maximum: u64| json!({"type":"integer","minimum":1,"maximum":maximum});
    let strings = |n: usize| json!({"type":"array","maxItems":n,"items":{"type":"string"}});
    if indexed {
        list.push(tool("runtime_plan_probes", "Plan deterministic observations from the startup index, without running a process.",
            json!({"target":{"type":"string"},"open_only":{"type":"boolean"},"include_global_writes":{"type":"boolean"},
                "max_probes":limit(MAX_PROBES as u64)}), &[]));
    }
    if live {
        let argv = json!({"type":"array","maxItems":MAX_ARGUMENTS,"items":{"type":"string"},
            "description":format!("Arguments for the startup executable, each at most {MAX_ARGUMENT_BYTES} UTF-8 bytes.")});
        let mut observe = json!({"plan_open":{"type":"boolean"},"plan_all":{"type":"boolean"},
            "probes":strings(MAX_PROBES),"watches":strings(MAX_PROBES),"max_events":limit(MAX_EVENTS as u64),"timeout_ms":limit(MAX_TIMEOUT_MS)});
        let mut probe = observe.clone();
        probe["args"] = argv.clone();
        let common = json!({"not":{"required":["plan_open","plan_all"],"properties":{"plan_open":{"const":true},"plan_all":{"const":true}}}});
        let mut live_probe = tool("runtime_probe", "Collect typed runtime observations on the startup ELF.", probe, &[]);
        live_probe["inputSchema"]["allOf"] = json!([common]);
        list.push(live_probe);
        let mut diff = tool("runtime_diff_exec", "Compare native execution with lifted IR at the same function return.",
            json!({"symbol":{"type":"string"},"entry":{"type":"string","description":"Link-time hexadecimal ELF address; static@HEX includes the analysis load base."},
                "mem_span":strings(MAX_SPANS),"mem_abs":strings(MAX_SPANS),"stack_bytes":limit(u64::from(MAX_STACK_BYTES)),
                "max_steps":limit(MAX_STEPS),"timeout_ms":limit(MAX_TIMEOUT_MS),"chase_depth":limit(MAX_CHASE_DEPTH as u64),"args":argv}), &[]);
        diff["inputSchema"]["oneOf"] = json!([{"required":["symbol"]},{"required":["entry"]}]);
        list.push(diff);
        observe["run_a"] = argv.clone();
        observe["run_b"] = argv;
        let mut diverge = tool("runtime_diverge", "Compare native observations from two argument lists on the startup ELF.",
            observe, &["run_a", "run_b"]);
        diverge["inputSchema"]["allOf"] = json!([common]);
        list.push(diverge);
    }
    list
}

pub(super) fn run(name: &str, arguments: Value, context: &mut ToolContext<'_, '_, '_>, live: Option<LiveImage<'_>>) -> ToolResult {
    if arguments.as_object().is_some_and(|obj| obj.values().any(Value::is_null)) { return Err(invalid("runtime arguments cannot be null")); }
    if name == "runtime_plan_probes" {
        let args: PlanArgs = parse(arguments)?;
        let session = &mut context.active.as_mut().ok_or_else(|| invalid("runtime_plan_probes requires --index at startup"))?.session;
        return Ok(runtime::plan(session, args).and_then(|plan| {
            serde_json::to_writer(&mut context.out, &runtime::plan_json(&plan, session)).map_err(|e| e.to_string())?;
            writeln!(context.out).map_err(|e| e.to_string())
        }));
    }
    let image = live.ok_or_else(|| invalid("live runtime requires --elf and --allow-live-runtime at startup"))?;
    let index = context.active.as_mut().map(|active| &mut active.session);
    Ok(match name {
        "runtime_probe" => {
            let (options, args) = parse::<ProbeArgs>(arguments)?.split();
            runtime::probe(image, index, options, &args, None).and_then(|r| runtime::write_probe(&r, image.elf, Format::Json, &mut context.out))
        }
        "runtime_diff_exec" => runtime::diff(image, parse::<DiffArgs>(arguments)?, None)
            .and_then(|r| runtime::write_diff(&r, Format::Json, &mut context.out)),
        "runtime_diverge" => {
            let (options, a, b) = parse::<DivergeArgs>(arguments)?.split();
            runtime::diverge(image, index, options, &a, &b, None).and_then(|r| runtime::write_divergence(&r, Format::Json, &mut context.out))
        }
        _ => return Err(invalid("unknown runtime tool")),
    })
}
