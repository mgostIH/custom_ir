//! Standalone v3r3 gate. Stdin is LE64(expected length), expected, packet.
//! No Cargo or prover dependency. Rebuild directly with rustc and --extern
//! ir_cert_check pointing at the std-only rlib.
#![forbid(unsafe_code)]
use ir_cert_check::{
    CheckerLimits,
    induction::Progress,
    theorem_v3::{Grade, verify},
};
use std::io::{self, Read};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let expected_grade = match (args.next().as_deref().and_then(|s| s.to_str()), args.next()) {
        (Some("lifted"), None) => (Grade::LiftedIr, Some(Progress::Ranked)),
        (Some("math"), None) => (Grade::Mathematical, None),
        _ => return Err("expected lifted or math".into()),
    };
    // Large procedures replay many separate VCs. Counters aggregate scratch
    // allocation and original clauses across all of them, including freed VCs.
    let limits = CheckerLimits {
        max_certificate_bytes: 1 << 30,
        max_declarations: 1_000_000,
        max_expressions: 4_000_000,
        max_proofs: 2_000_000,
        max_work: 1usize.saturating_mul(1 << 30).saturating_mul(256),
        max_allocated_bytes: 1usize.saturating_mul(1 << 30).saturating_mul(512),
        max_cnf_clauses: 100_000_000,
        max_lrat_steps: 32_000_000,
        max_lrat_hints: 256_000_000,
        ..CheckerLimits::default()
    };
    let mut input = io::stdin().lock();
    let mut header = [0; 8];
    input.read_exact(&mut header)?;
    let len = usize::try_from(u64::from_le_bytes(header))?;
    if len > limits.max_certificate_bytes {
        return Err("oversize expected problem".into());
    }
    let mut expected = Vec::new();
    expected.try_reserve_exact(len)?;
    expected.resize(len, 0);
    input.read_exact(&mut expected)?;
    let mut packet = Vec::new();
    input
        .take(limits.max_certificate_bytes as u64 + 1)
        .read_to_end(&mut packet)?;
    let checked = verify(&expected, &packet, limits)?;
    if (checked.grade(), checked.progress()) != expected_grade {
        return Err("wrong statement grade or progress".into());
    }
    Ok(())
}
