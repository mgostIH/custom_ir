//! Standalone binary. `rustc` links only the std-only ir-cert-check rlib.
#![forbid(unsafe_code)]
use ir_cert_check::{
    CheckerLimits,
    induction::Progress,
    theorem_v2::{self, Grade},
};
use std::{
    env, fs,
    io::{self, BufReader, Read},
    process::ExitCode,
};

fn frame(input: &mut impl Read, max: usize) -> io::Result<Option<Vec<u8>>> {
    let mut size = [0; 4];
    if input.read(&mut size[..1])? == 0 {
        return Ok(None);
    }
    input.read_exact(&mut size[1..])?;
    let n = u32::from_le_bytes(size) as usize;
    if n > max {
        return Err(io::Error::other("frame limit"));
    }
    let mut bytes = vec![0; n];
    input.read_exact(&mut bytes)?;
    Ok(Some(bytes))
}

fn main() -> io::Result<ExitCode> {
    let mut files = env::args_os().skip(1);
    let mut open = || {
        files
            .next()
            .ok_or_else(|| io::Error::other("expected problem and proof files"))
            .and_then(fs::File::open)
            .map(BufReader::new)
    };
    let mut problems = open()?;
    let mut proofs = open()?;
    let limits = CheckerLimits::default();
    let mut count = 0;
    while let Some(problem) = frame(&mut problems, limits.max_certificate_bytes)? {
        let proof = frame(&mut proofs, limits.max_certificate_bytes)?
            .ok_or_else(|| io::Error::other("missing proof"))?;
        let verified = match theorem_v2::verify(&problem, &proof, limits) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("trace {count}: {e}");
                return Ok(ExitCode::FAILURE);
            }
        };
        if verified.grade() != Grade::LiftedIr || verified.progress() != Some(Progress::Ranked) {
            return Err(io::Error::other("unexpected theorem grade"));
        }
        count += 1;
    }
    if count == 0 || frame(&mut proofs, limits.max_certificate_bytes)?.is_some() {
        return Err(io::Error::other("incomplete frame pair"));
    }
    println!("{count} LiftedIr Ranked");
    Ok(ExitCode::SUCCESS)
}
