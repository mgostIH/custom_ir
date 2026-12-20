//! Strict x86 preflight. The receipt checker regenerates the affine frame and
//! payload obligations from immutable machine windows on every admission.
use super::{
    Outcome, Result,
    cli::{Check, Options},
    contract, evidence, export, load, proofs,
};
use crate::{
    elf,
    inspect::executable::{elf_body_bytes, elf_decode, elf_symbol},
};
use ir_core::ast::Width;
use ir_sat::{
    receipt::{MachineKind, Program, stack_obligation},
    spec::{ExactLimits, Verdict, exact},
};
use std::{io::Write, path::Path};

pub(super) struct Input<'a> {
    pub elf: &'a Path,
    pub symbol: &'a str,
    pub spec: &'a Path,
    pub contract: &'a Path,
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
    let entry = elf_symbol(&image, input.symbol)?;
    let len = image
        .extent(entry)
        .ok_or("stack return requires an executable function with an extent")?;
    let bytes = elf_body_bytes(&image, &raw, &image.mappings(), entry, len)?;
    let lifter = elf::analysis_lifter(false);
    let windows = export::windows(entry, options.lift_budget, Width::B64, |at| {
        elf_decode(&image, entry, at, &lifter)
    })?;
    let program = Program::mapped(
        MachineKind::X86SysVElf64,
        &arch_x86::SYSV,
        &lifter,
        entry.pc,
        (&raw,image.base,bytes),
        entry,
        &windows,
    )?;
    let contract = contract::read(input.contract, None, options.max_bytes, Some(&arch_x86::SYSV))?;
    let mut payload = contract.clone();
    let binary = stack_obligation(&program, &spec, &mut payload, limits.max_bytes)?;
    if let Some(record) = record {
        record["contract"] = evidence::contract(&contract);
        record["stack_return_adjust"] = arch_x86::SYSV.call_return_stack_adjust.into();
    }
    let certificate = match exact(&binary, &spec, &payload, ExactLimits { drat: true, ..limits })? {
        Verdict::ProvedEquivalent { certificate } => certificate,
        Verdict::Counterexample(item) => {
            writeln!(
                out,
                "Abstract payload mismatch: guest {:?}, spec {:?}",
                item.binary_outputs, item.spec_outputs
            )?;
            if let Some(record) = record {
                record["witness_provenance"] = "Abstract".into();
            }
            return Ok(Outcome::NotProved);
        }
        Verdict::ProvedPartial { .. } | Verdict::InvariantFailed(_) | Verdict::DifferentialPassed { .. } => return Err("stack-return payload not proved".into()),
    };
    let prepared = export::Prepared {
        program,
        dependencies: vec![],
        admitted: None,
    };
    let requests = proofs::package(Some(prepared), &binary, &spec, &contract, &certificate)?;
    proofs::publish([options.export_summary, proof_dir], &requests, out, record)?;
    *decision = evidence::VerificationResult::Total((&certificate).into(), Box::default());
    writeln!(
        out,
        "{}: normal stack return, intact return slot, exit SP = entry SP + {}",
        decision.heading(),
        arch_x86::SYSV.call_return_stack_adjust
    )?;
    Ok(Outcome::Success)
}
