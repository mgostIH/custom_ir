//! Compiled directly with rustc by ir-sat/tests/cert_algebra.rs. The two
//! frames are independent: pre-solve statement tables, then untrusted proof.
use std::io::{self, Read};
use std::process::ExitCode;

use ir_cert_check::{CheckerBudget, CheckerLimits, ErrorKind, ExpectedProblem, verify, wire};

fn frame(input: &mut impl Read, max: usize) -> io::Result<Vec<u8>> {
    let mut size = [0; 4];
    input.read_exact(&mut size)?;
    let n = u32::from_le_bytes(size) as usize;
    if n > max {
        return Err(io::Error::other("oversized certificate frame"));
    }
    let mut bytes = vec![0; n];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let limits = CheckerLimits::default();
    let mut input = io::stdin().lock();
    let statement = frame(&mut input, limits.max_certificate_bytes)?;
    let certificate = frame(&mut input, limits.max_certificate_bytes)?;
    if input.read(&mut [0])? != 0 {
        return Err("trailing frame".into());
    }
    let result = if certificate.starts_with(ir_cert_check::theorem_v3::PROFILE.as_bytes()) {
        ir_cert_check::theorem_v3::verify(&statement, &certificate, limits).map(|verified| {
            (
                verified.budget().work(),
                verified.budget().allocated_bytes(),
            )
        })
    } else {
        let arena = wire::decode(&statement, &mut CheckerBudget::new(limits))?;
        let problem = ExpectedProblem {
            declarations: &arena.declarations,
            expressions: &arena.expressions,
            contexts: &arena.contexts,
            conclusion: &arena.proofs.last().ok_or("missing statement")?.conclusion,
        };
        verify(&problem, &certificate, limits).map(|verified| {
            (
                verified.budget().work(),
                verified.budget().allocated_bytes(),
            )
        })
    };
    match result {
        Ok((work, allocated)) => {
            let mut budget = CheckerBudget::new(limits);
            let reencoded =
                if certificate.starts_with(ir_cert_check::theorem_v3::PROFILE.as_bytes()) {
                    wire::theorem_v3::encode(&wire::theorem_v3::decode(&certificate, &mut budget)?)?
                } else {
                    wire::encode(&wire::decode(&certificate, &mut budget)?)?
                };
            if reencoded != certificate {
                return Err("noncanonical round trip".into());
            }
            println!(
                "verified bytes={} work={} allocated={}",
                certificate.len(),
                work,
                allocated
            );
            Ok(ExitCode::SUCCESS)
        }
        Err(error) => {
            eprintln!("{error}");
            Ok(ExitCode::from(match error.kind {
                ErrorKind::InvalidRule => 2,
                ErrorKind::Malformed => 3,
                ErrorKind::ExpectedMismatch => 4,
                ErrorKind::MathematicallyFalse | ErrorKind::BudgetExceeded => 5,
            }))
        }
    }
}
