//! The CLI has no proof checker or seal. Publish original requests, reopen
//! through the common admission kernel, and render only its checked evidence.
use super::{Result, evidence, export::Prepared};
use ir_core::{ast::Function, provenance::Address};
use ir_sat::{
    receipt::{self, ExactMethod, MachineKind, Program, Request, wire},
    spec::{Certificate, Contract},
};
use std::{io::Write, path::Path};

pub(super) fn describe(certificate: &Certificate) -> String {
    match certificate {
        Certificate::Drat(_) => "DRAT refutation".into(),
        Certificate::SmtUnsat => "sat-smt UNSAT".into(),
        Certificate::Exhaustive { domain_size } => format!("exhaustive evaluation of {domain_size} inputs"),
        Certificate::Inductive(proof) => {
            let cuts: Vec<String> = proof.cuts.iter().map(|b| format!("bb{b}")).collect();
            let mut kinds = std::collections::BTreeMap::<String, usize>::new();
            for query in &proof.queries {
                *kinds.entry(describe(&query.certificate)).or_default() += 1;
            }
            let kinds: Vec<_> = kinds.into_iter().map(|(kind, n)| format!("{n} {kind}")).collect();
            format!(
                "inductive at cut points {} ({} obligation queries: {}; termination {})",
                cuts.join(", "),
                proof.queries.len(),
                kinds.join(", "),
                if proof.termination { "proved" } else { "not proved" }
            )
        }
    }
}

pub(super) fn package(
    prepared: Option<Prepared>,
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    certificate: &Certificate,
) -> Result<Vec<Request>> {
    let (program, mut requests) = match prepared {
        Some(p) => (p.program, p.dependencies),
        None => (
            Program::supplied(
                Address {
                    context: arch_gba::THUMB,
                    pc: 0,
                },
                MachineKind::GbaAapcs,
                &arch_gba::AAPCS,
                binary.clone(),
            )?,
            vec![],
        ),
    };
    let method = match certificate {
        Certificate::Drat(_) => ExactMethod::ExactSatDrat,
        Certificate::SmtUnsat => ExactMethod::ExactSmtUnsat,
        Certificate::Exhaustive { .. } => ExactMethod::ExactExhaustive,
        Certificate::Inductive(_) => ExactMethod::ExactInductive,
    };
    requests.push(Request::verification(program, spec.clone(), contract.clone(), method)?);
    Ok(requests)
}

pub(super) fn publish(
    dirs: [Option<&Path>; 2],
    requests: &[Request],
    out: &mut impl Write,
    record: &mut Option<serde_json::Value>,
) -> Result<()> {
    let mut previous = None;
    for (name, dir) in ["receipt", "proof_manifest"].into_iter().zip(dirs) {
        let Some(dir) = dir else { continue };
        let path = dir.join("manifest.json");
        if previous != Some(dir) {
            receipt::publish(dir, requests)?;
            let plan = receipt::admit(dir, requests)?;
            if previous.is_none() {
                evidence::checked(&plan, out, record)?;
            }
            previous = Some(dir);
        }
        if let Some(record) = record {
            record["artifacts"][name] = serde_json::json!(path);
        }
        writeln!(out, "{} / {}: {}", wire::PACKAGE, wire::DAG, path.display())?;
    }
    Ok(())
}
