use std::collections::BTreeMap;
use std::io::Write;

use ir_core::ast::Bits;
use ir_core::provenance::Address;
use ir_sat::concolic::{Exploration, Inputs};
use serde_json::{Value, json};

use crate::eval::Guest;

use super::lift::LiftedProgram;

#[allow(clippy::too_many_arguments)]
pub(super) fn render_json(
    machine: Option<(&Guest<'_, '_>, &LiftedProgram)>,
    entry: Option<Address>,
    target: Option<&str>,
    exploration: &Exploration,
    root_branch_outcomes: usize,
    undefined_flags_reads: u64,
    elapsed_ms: f64,
    seed_file: Option<String>,
) -> Value {
    let format_inputs = |inputs: &Inputs| -> Value {
        let regs: BTreeMap<String, String> = inputs
            .registers
            .iter()
            .map(|(&id, bits)| {
                let name = machine
                    .and_then(|(g, _)| g.reg_name(id).ok().map(str::to_owned))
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

    let winner = exploration.winning_run.map(|idx| {
        let run = &exploration.runs[idx];
        let trap_pc = run
            .trap
            .and_then(|t| machine.and_then(|(_, p)| p.pc_of_site(t.function, t.site)))
            .map(|a| format!("{:#x}", a.pc));
        json!({
            "run_index": idx,
            "exit": format!("{:?}", run.exit),
            "trap_pc": trap_pc,
            "inputs": format_inputs(&run.inputs),
        })
    });

    let traps: Vec<Value> = exploration
        .coverage
        .traps
        .iter()
        .map(|trap| {
            let pc = machine
                .and_then(|(_, p)| p.pc_of_site(trap.function, trap.site))
                .map(|a| format!("{:#x}", a.pc));
            json!({"site": format!("{:?}", trap.site), "pc": pc, "reason": trap.reason.to_string()})
        })
        .collect();

    let indirect_targets: Vec<Value> = exploration
        .coverage
        .scoped_indirect
        .iter()
        .map(|(scope, ind)| {
            json!({
                "function": scope.map(|a| format!("{:#x}", a.pc)),
                "site": format!("{:?}", ind.site),
                "target": format!("{:#x}", ind.address.pc),
                "context": ind.address.context.0,
            })
        })
        .collect();

    let failures: Vec<Value> = exploration
        .failures
        .iter()
        .take(16)
        .map(|f| json!({"goal": format!("{:?}", f.candidate.goal), "error": f.error}))
        .collect();

    let s = exploration.solver_stats;
    let mut incomplete_reasons: Vec<&'static str> = Vec::new();
    if exploration.run_limit_reached {
        incomplete_reasons.push("run_limit_reached");
    }
    if !exploration.indirect_complete {
        incomplete_reasons.push("indirect_incomplete");
    }
    if s.clipped_queries > 0 {
        incomplete_reasons.push("solver_budget_clipped");
    }
    if !exploration.failures.is_empty() {
        incomplete_reasons.push("run_failures");
    }
    if exploration.coverage_pruned > 0 {
        incomplete_reasons.push("coverage_pruned");
    }
    if exploration.concretizations > 0 {
        incomplete_reasons.push("address_or_payload_concretized");
    }
    if exploration.fp_non_trapping_pins > 0 {
        incomplete_reasons.push("fp_non_trapping_assumed");
    }
    if exploration.fp_trap_exit_pruned > 0 {
        incomplete_reasons.push("fp_trap_exit_pruned");
    }
    if exploration.rom_table_restricted > 0 {
        incomplete_reasons.push("rom_table_restricted");
    }
    if exploration.rom_address_class_restricted > 0 {
        incomplete_reasons.push("rom_address_class_restricted");
    }
    if exploration.unimplemented_traps > 0 {
        incomplete_reasons.push("unimplemented_instruction_hit");
    }
    if exploration.consistency_unevaluated > 0 {
        incomplete_reasons.push("consistency_check_unevaluated");
    }
    if undefined_flags_reads > 0 {
        incomplete_reasons.push("x86_undefined_flags_fixed_zero");
    }
    let verdict = if target.is_some() {
        if exploration.target_reached {
            "reached"
        } else if !incomplete_reasons.is_empty() {
            "unknown"
        } else {
            "not_reached"
        }
    } else {
        "explored"
    };

    json!({
        "verdict": verdict,
        "entry": entry.map(|a| format!("{:#x}", a.pc)),
        "target": target,
        "target_reached": exploration.target_reached,
        "runs": exploration.runs.len(),
        "failures_count": exploration.failures.len(),
        "failures": failures,
        "run_limit_reached": exploration.run_limit_reached,
        "indirect_complete": exploration.indirect_complete,
        "incomplete_reasons": incomplete_reasons,
        "coverage_pruned": exploration.coverage_pruned,
        "fp_trap_exit_pruned": exploration.fp_trap_exit_pruned,
        "rom_table_restricted": exploration.rom_table_restricted,
        "rom_address_class_restricted": exploration.rom_address_class_restricted,
        "unimplemented_traps": exploration.unimplemented_traps,
        "consistency_unevaluated": exploration.consistency_unevaluated,
        "undefined_flags_reads": undefined_flags_reads,
        "concretizations": exploration.concretizations,
        "branches_covered": exploration.coverage.branches.len(),
        "scoped_branches_covered": exploration.coverage.total_branches(),
        "root_branch_outcomes": root_branch_outcomes,
        "indirect_targets": indirect_targets,
        "traps": traps,
        "winner": winner,
        "seed_file": seed_file,
        "elapsed_ms": elapsed_ms,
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
