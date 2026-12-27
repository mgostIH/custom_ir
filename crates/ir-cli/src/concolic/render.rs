//! Render owned [`ir_sdk::concolic::ConcolicReport`] values as CLI JSON or text.
//!
//! Limitation classification lives exclusively in `ir_sdk::concolic::SearchLimitation`
//! and `ir_sdk::concolic::collect_limitations`.

use std::collections::BTreeMap;
use std::io::Write;

use ir_core::ast::Bits;
use ir_sdk::concolic::{ConcolicInputs, ConcolicReport, SearchLimitation};
use serde_json::{Value, json};

pub(super) fn render_json(report: &ConcolicReport) -> Value {
    let format_inputs = |inputs: &ConcolicInputs| -> Value {
        let regs: BTreeMap<String, String> = inputs
            .registers
            .iter()
            .map(|(&id, bits)| {
                let name = report
                    .reg_names
                    .get(&id)
                    .map(|s| (*s).to_owned())
                    .unwrap_or_else(|| format!("r{}", id.0));
                (name, format_bits(bits))
            })
            .collect();
        let params: Vec<String> = inputs.params.iter().map(format_bits).collect();
        let mem: BTreeMap<String, String> = inputs
            .memory
            .iter()
            .map(|(&addr, &byte)| (format!("{addr:#x}"), format!("{byte:02x}")))
            .collect();
        json!({"params": params, "registers": regs, "memory": mem})
    };

    let winner = report.winner().map(|case| {
        let trap_pc = case.trap.as_ref().and_then(|t| t.pc).map(|a| format!("{:#x}", a.pc));
        json!({
            "run_index": case.run_index,
            "exit": format!("{:?}", case.exit),
            "trap_pc": trap_pc,
            "inputs": format_inputs(&case.inputs),
        })
    });

    let traps: Vec<Value> = report
        .traps
        .iter()
        .map(|trap| {
            let pc = trap.pc.map(|a| format!("{:#x}", a.pc));
            json!({"site": format!("{:?}", trap.site), "pc": pc, "reason": trap.reason.to_string()})
        })
        .collect();

    let indirect_targets: Vec<Value> = report
        .indirect_targets
        .iter()
        .map(|ind| {
            json!({
                "function": ind.function.map(|a| format!("{:#x}", a.pc)),
                "site": format!("{:?}", ind.site),
                "target": format!("{:#x}", ind.address.pc),
                "context": ind.address.context.0,
            })
        })
        .collect();

    let failures: Vec<Value> = report
        .failures
        .iter()
        .map(|f| json!({"goal": f.goal, "error": f.error}))
        .collect();

    let incomplete_reasons: Vec<&'static str> = report
        .incomplete
        .iter()
        .copied()
        .map(SearchLimitation::as_str)
        .collect();

    let s = report.solver;
    json!({
        "verdict": report.outcome.as_str(),
        "entry": report.entry.map(|a| format!("{:#x}", a.pc)),
        "target": report.target,
        "target_reached": report.outcome == ir_sdk::concolic::ConcolicOutcome::Reached,
        "runs": report.runs,
        "failures_count": report.failures_count,
        "failures": failures,
        "run_limit_reached": report.run_limit_reached,
        "indirect_complete": report.indirect_complete,
        "incomplete_reasons": incomplete_reasons,
        "coverage_pruned": report.coverage_pruned,
        "fp_trap_exit_pruned": report.fp_trap_exit_pruned,
        "rom_table_restricted": report.rom_table_restricted,
        "rom_address_class_restricted": report.rom_address_class_restricted,
        "unimplemented_traps": report.unimplemented_traps,
        "consistency_unevaluated": report.consistency_unevaluated,
        "undefined_flags_reads": report.undefined_flags_reads,
        "concretizations": report.concretizations,
        "branches_covered": report.branches_covered,
        "scoped_branches_covered": report.scoped_branches_covered,
        "root_branch_outcomes": report.root_branch_outcomes,
        "indirect_targets": indirect_targets,
        "traps": traps,
        "winner": winner,
        "seed_file": report.seed_file,
        "elapsed_ms": report.elapsed_ms,
        "solver": {
            "queries": s.queries,
            "sat": s.sat,
            "unsat": s.unsat,
            "unknown": s.unknown,
            "clipped_queries": s.clipped_queries,
            "ticks": s.ticks,
            "gates": s.gates,
            "conflicts": s.conflicts,
            "decisions": s.decisions,
        },
    })
}

pub(super) fn write_text(out: &mut impl Write, report: &Value) -> Result<(), String> {
    writeln!(
        out,
        "verdict: {} (runs: {}, failures: {}, branches: {}/{}, scoped: {}, indirect: {}, traps: {})",
        report["verdict"].as_str().unwrap_or("?"),
        report["runs"],
        report["failures_count"],
        report["branches_covered"],
        report["root_branch_outcomes"],
        report["scoped_branches_covered"],
        report["indirect_targets"].as_array().map_or(0, Vec::len),
        report["traps"].as_array().map_or(0, Vec::len),
    )
    .map_err(|e| e.to_string())?;
    if let Some(target) = report["target"].as_str() {
        writeln!(out, "target: {target} (reached: {})", report["target_reached"])
            .map_err(|e| e.to_string())?;
    }
    if let Some(reasons) = report["incomplete_reasons"].as_array()
        && !reasons.is_empty()
    {
        writeln!(out, "incomplete: {}", report["incomplete_reasons"]).map_err(|e| e.to_string())?;
    }
    if let Some(winner) = report["winner"].as_object() {
        writeln!(out, "winner: run #{} exit={}", winner["run_index"], winner["exit"])
            .map_err(|e| e.to_string())?;
        writeln!(out, "  inputs: {}", winner["inputs"]).map_err(|e| e.to_string())?;
    }
    if let Some(path) = report["seed_file"].as_str() {
        writeln!(out, "seed: {path}").map_err(|e| e.to_string())?;
    }
    let s = &report["solver"];
    writeln!(
        out,
        "solver: queries={} sat={} unsat={} unknown={} clipped={} ticks={} gates={} elapsed={:.2}ms",
        s["queries"],
        s["sat"],
        s["unsat"],
        s["unknown"],
        s["clipped_queries"],
        s["ticks"],
        s["gates"],
        report["elapsed_ms"].as_f64().unwrap_or(0.0),
    )
    .map_err(|e| e.to_string())
}

fn format_bits(bits: &Bits) -> String {
    if bits.width().bits() <= 64 {
        format!("{:#x}", bits.low_u64())
    } else {
        let mut s = String::from("0x");
        for b in bits.to_le_bytes().iter().rev() {
            s.push_str(&format!("{b:02x}"));
        }
        s
    }
}
