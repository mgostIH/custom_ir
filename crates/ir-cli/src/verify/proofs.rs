//! The CLI has no proof checker or seal. Publish original requests, reopen
//! through the common admission kernel, and render only its checked evidence.
use super::{Result, evidence, export::Prepared};
use ir_core::{ast::Function, provenance::Address};
use ir_sat::{
    receipt::{ExactMethod, MachineKind, Program, Request, wire},
    spec::{Certificate, Contract},
};
use std::{io::Write, path::Path};

pub(super) fn describe(certificate: &Certificate) -> String {
    ir_sdk::verify::describe_certificate(certificate)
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
                    context: arch_common::registers::gba::THUMB,
                    pc: 0,
                },
                MachineKind::GbaAapcs,
                &arch_common::abi::AAPCS,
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

fn directory_key(dir: &Path) -> std::io::Result<std::path::PathBuf> {
    if dir.try_exists()? { dir.canonicalize() } else { std::path::absolute(dir) }
}

/// Check aliases before retiring anything. Keep the original paths for
/// admission so canonicalization never bypasses its no-symlink policy.
pub(super) fn retire(input: Option<&Path>, outputs: [Option<&Path>; 2]) -> Result<()> {
    ir_sdk::verify::retire_package_dirs(input, outputs).map_err(Into::into)
}

pub(super) fn publish(
    dirs: [Option<&Path>; 2],
    requests: &[Request],
    force_original: bool,
    out: &mut impl Write,
    record: &mut Option<serde_json::Value>,
) -> Result<()> {
    let mut previous = None;
    for (name, dir) in ["receipt", "proof_manifest"].into_iter().zip(dirs) {
        let Some(dir) = dir else { continue };
        let path = dir.join("manifest.json");
        let key = directory_key(dir)?;
        if previous.as_ref() != Some(&key) {
            let policy = if force_original {
                ir_sdk::CalleePolicy::ForceOriginal
            } else {
                ir_sdk::CalleePolicy::ProjectVerified
            };
            ir_sdk::verify::publish_package(dir, requests, policy)?;
            let (plan, recheck_telemetry) = ir_sdk::verify::admit_package(dir, requests, policy)?;
            if previous.is_none() {
                evidence::checked(&plan, out, record)?;
                if let Some(record) = record {
                    record["recheck_telemetry"] = super::telemetry_json(&recheck_telemetry, force_original, None, None, &Err(String::new()));
                }
                super::print_telemetry("Recheck", &recheck_telemetry, force_original, out)?;
            }
            previous = Some(dir.canonicalize()?);
        }
        if let Some(record) = record {
            record["artifacts"][name] = serde_json::json!(path);
        }
        writeln!(out, "{} / {}: {}", wire::PACKAGE, wire::DAG, path.display())?;
    }
    Ok(())
}
