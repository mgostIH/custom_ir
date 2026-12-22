//! SysV normal-return verification over the unmodified live lift.
use super::{
    Outcome, Result,
    cli::{Check, Options, StackEntry},
    contract, evidence, export, load, proofs,
};
use ir_image::elf;
use crate::inspect::executable::elf_symbol;
use ir_core::provenance::Address;
use ir_sat::{
    receipt::bind_machine,
    spec::{ExactLimits, Verdict, exact},
};
use std::{io::Write, path::Path};

pub(super) struct Input<'a> {
    pub elf: &'a Path,
    pub entry: StackEntry<'a>,
    pub spec: &'a Path,
    pub contract: &'a Path,
}

pub(super) fn resolve_entry(image: &elf::Executable, entry: StackEntry<'_>) -> Result<Address> {
    match entry {
        StackEntry::Symbol(name) => Ok(elf_symbol(image, name)?),
        StackEntry::Pc(pc) => {
            let at = Address { context: arch_common::registers::x86::LONG, pc };
            if image.extent(at).is_none() {
                return Err(format!("x86-64 entry {pc:#x} has no executable function extent").into());
            }
            Ok(at)
        }
    }
}

pub(super) fn run(
    input: Input<'_>,
    options: &Options<'_>,
    out: &mut impl Write,
    record: &mut Option<serde_json::Value>,
    decision: &mut evidence::VerificationResult,
) -> Result<Outcome> {
    let Check::Exact { limits, proof_dir } = options.check else {
        return Err("stack return needs an exact proof".into());
    };
    let spec = load::ir(input.spec)?;
    let raw = load::read_elf(input.elf)?;
    let image = elf::Executable::load(&raw, None)?;
    let entry = resolve_entry(&image, input.entry)?;
    let prepared = export::prepare_x86(&image, &raw, entry, options.callee_summary, options.mxcsr, options.lift_budget)?;
    let mut contract = contract::read(input.contract, None, options.max_bytes, Some(&arch_common::abi::SYSV))?;
    if let Some(claim) = options.guarded_return {
        export::predicate(&mut contract, &spec, claim)?;
        writeln!(
            out,
            "Guarded postcondition: entry(r{}) >= {} => exit(r{}) < entry(r{})",
            claim.divisor, claim.min, claim.result, claim.divisor
        )?;
    }
    bind_machine(&prepared.program, &mut contract, limits.max_bytes)?;
    let live = prepared.program.shared_original();
    let binary = live.function();
    if let Some(record) = record {
        record["contract"] = evidence::contract(&contract);
        record["stack_return_adjust"] = arch_common::abi::SYSV.call_return_stack_adjust.into();
    }
    let verdict = exact(binary, &spec, &contract, ExactLimits { drat: true, ..limits }).map_err(|why| {
        // Refine a failure diagnostic only. Static frame recovery never
        // discharges a return or replaces an instruction in the proof.
        match ir_analysis::frame::check_stack_return(binary, &arch_common::abi::SYSV) {
            Err(frame) => format!("{frame}: {why}"),
            Ok(_) => why,
        }
    })?;
    let certificate = match verdict {
        Verdict::ProvedEquivalent { certificate } => certificate,
        Verdict::Counterexample(item) => {
            writeln!(
                out,
                "Counterexample: guest {:?}, spec {:?}",
                item.binary_outputs, item.spec_outputs
            )?;
            if let Some(record) = record {
                record["witness_provenance"] = "Replayed".into();
                record["reason"] = "stack_return_output_mismatch".into();
            }
            return Ok(Outcome::NotProved);
        }
        Verdict::ProvedPartial { .. } | Verdict::InvariantFailed(_) | Verdict::DifferentialPassed { .. } => {
            return Err("stack return not proved".into());
        }
    };
    let requests = proofs::package(Some(prepared), binary, &spec, &contract, &certificate)?;
    proofs::publish([options.export_summary, proof_dir], &requests, false, out, record)?;
    *decision = evidence::VerificationResult::Total((&certificate).into(), contract.proof_premises().into_iter().collect());
    writeln!(
        out,
        "{}: normal stack return, intact return slot, exit SP = entry SP + {}",
        decision.heading(),
        arch_common::abi::SYSV.call_return_stack_adjust
    )?;
    Ok(Outcome::Success)
}
