//! MCP handler for `concolic_explore`.
use std::collections::BTreeMap;
use std::io::Write;

use serde::Deserialize;
use serde_json::Value;

use crate::concolic::{self, Request, Sink};
use crate::eval::Literal;
use crate::format::TextFormat;

use super::{ToolContext, ToolResult, invalid, parse, present_string};

fn present_literal<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<Literal>, D::Error> {
    Literal::deserialize(deserializer).map(Some)
}

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct ConcolicArgs {
    #[serde(default, deserialize_with = "present_string")]
    ir: Option<String>,
    #[serde(default, deserialize_with = "present_literal")]
    entry: Option<Literal>,
    #[serde(default, deserialize_with = "present_literal")]
    target: Option<Literal>,
    sym_regs: Vec<String>,
    sym_ram: Vec<String>,
    regs: BTreeMap<String, Literal>,
    memory: Vec<String>,
    #[serde(default, deserialize_with = "present_string")]
    reach: Option<String>,
    #[serde(default, deserialize_with = "present_string")]
    sink: Option<String>,
    inline_depth: usize,
    max_runs: usize,
    max_steps: usize,
    max_ticks: u64,
    max_gates: usize,
    indirect_targets: usize,
    assume_default_mxcsr: bool,
    include_initial_data: bool,
    format: TextFormat,
}

impl Default for ConcolicArgs {
    fn default() -> Self {
        let req = Request::default();
        Self {
            ir: None,
            entry: None,
            target: None,
            sym_regs: Vec::new(),
            sym_ram: Vec::new(),
            regs: BTreeMap::new(),
            memory: Vec::new(),
            reach: None,
            sink: None,
            inline_depth: req.inline_depth,
            max_runs: req.max_runs,
            max_steps: req.max_steps,
            max_ticks: req.max_ticks,
            max_gates: req.max_gates,
            indirect_targets: req.indirect_targets,
            assume_default_mxcsr: req.assume_default_mxcsr,
            include_initial_data: req.include_initial_data,
            format: TextFormat::Json,
        }
    }
}

pub(super) fn concolic_explore(arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
    let args: ConcolicArgs = parse(arguments)?;
    if args.regs.len() > crate::eval::MAX_REGS {
        return Err(invalid(format!("at most {} registers are allowed", crate::eval::MAX_REGS)));
    }
    if args.ir.is_some() && (args.entry.is_some() || args.target.is_some()) {
        return Err(invalid("inline ir cannot be combined with entry or target"));
    }
    if args.entry.is_some() && args.target.is_some() {
        return Err(invalid("specify either entry or target, not both"));
    }
    let sink = match args.sink.as_deref() {
        None => None,
        Some("trap") => Some(Sink::Trap),
        Some(other) => return Err(invalid(format!("invalid sink {other:?}; expected trap"))),
    };
    let req = Request {
        entry: args.entry.or(args.target),
        sym_regs: args.sym_regs,
        sym_ram: args.sym_ram,
        regs: args.regs.into_iter().collect(),
        mem: args.memory,
        reach: args.reach,
        sink,
        inline_depth: args.inline_depth,
        max_runs: args.max_runs,
        max_steps: args.max_steps,
        max_ticks: args.max_ticks,
        max_gates: args.max_gates,
        indirect_targets: args.indirect_targets,
        assume_default_mxcsr: args.assume_default_mxcsr,
        include_initial_data: args.include_initial_data,
        emit_seed: None,
        format: args.format,
    };
    req.validate().map_err(invalid)?;

    let report = if let Some(ir) = args.ir.as_deref() {
        context.index_metadata = false;
        concolic::explore_ir(ir, &req)
    } else if req.entry.is_some() {
        let Some(bound) = context.bound else {
            return Ok(Err("no guest image was bound at MCP startup".into()));
        };
        concolic::explore_image(bound.image, &req)
    } else {
        return Err(invalid("expected one of ir, entry, or target"));
    };

    Ok(report.and_then(|value| match req.format {
        TextFormat::Json => {
            serde_json::to_writer(&mut context.out, &value).map_err(|e| e.to_string())
        }
        TextFormat::Text => writeln!(
            context.out,
            "verdict: {} runs={} branches={}/{} traps={} indirect={}",
            value["verdict"].as_str().unwrap_or("?"),
            value["runs"],
            value["branches_covered"],
            value["root_branch_outcomes"],
            value["traps"].as_array().map_or(0, Vec::len),
            value["indirect_targets"].as_array().map_or(0, Vec::len),
        )
        .map_err(|e| e.to_string()),
    }))
}
