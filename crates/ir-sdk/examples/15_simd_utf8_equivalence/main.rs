//! Strict scalar and legacy-XMM SSSE3 UTF-8 equivalence over every valid
//! x86-64 input interval. Requires an x86-64 ELF compiler and rustc;
//! no guest code runs on the host. UTF8_CERT_DIR selects the parent of the
//! per-run trace directory printed after standalone verification.
#![forbid(unsafe_code)]

mod cases;
mod discovery;
mod image;
mod lemmas;
mod monitor;
mod portable;
mod stream;

use image::{Image, SCALAR, Scratch, VECTOR, dead_af};
use ir_sat::discovery::WordArena;
use ir_sdk::verify::script::{TerminationRequirement, compose_refinements};
use monitor::{Raw, StrictUtf8Spec};
use std::time::Instant;

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

fn main() -> Result<()> {
    let total = Instant::now();
    let dir = Scratch::new()?;
    let image = Image::build(&dir.0, None)?;
    let scalar = image.lift(SCALAR)?;
    let vector = image.lift(VECTOR)?;
    image.audit(&scalar, false)?;
    image.audit(&vector, true)?;
    assert_eq!(dead_af(&scalar) + dead_af(&vector), 0);
    let af = Image::build(&dir.0, Some("AUDIT_AF"))?;
    let sites = dead_af(&af.lift(SCALAR)?) + dead_af(&af.lift(VECTOR)?);
    assert!(sites > 0);
    println!(
        "Undefined flags: TEST companion {sites} sites taint AF only, no read or observable consumer; proof bodies use CMP, zero ReadInput sites"
    );
    let build = total.elapsed();
    let start = Instant::now();
    let mut arena = WordArena::new(64, 4096);
    let frozen = discovery::reference(&mut arena)?;
    let reference = start.elapsed();
    let first = Instant::now();
    let mut r = Raw::new();
    let spec = StrictUtf8Spec::new(&mut r)?;
    let request = stream::request(&spec, &scalar, &vector);
    let mut s = stream::solver();
    let dfa_proof = monitor::refinement(&mut s, &mut r, &spec.reference, &frozen)?;
    assert!(dfa_proof.statement().premises.is_empty());
    println!(
        "Authored monitor: sticky error, pending mask and immediate range; entry/byte/terminal refinement checked against all 9 x 256 frozen transitions"
    );
    let left = stream::refine(&mut s, &mut r, &spec, &image, &scalar, None)?;
    let scalar_proof = first.elapsed();
    let start = Instant::now();
    let learned = discovery::learn(&image, &vector, &left, frozen, &arena)?;
    let discover = reference + start.elapsed();
    let start = Instant::now();
    let proofs = lemmas::prove(&mut s, &mut r)?;
    let right = stream::refine(
        &mut s,
        &mut r,
        &spec,
        &image,
        &vector,
        Some((&proofs, &learned.support)),
    )?;
    let root = compose_refinements(&left, &right, &request)?;
    assert_eq!(root.request().termination, TerminationRequirement::Total);
    let prove = scalar_proof + start.elapsed();
    portable::symbolic(&image, &s, &r, &root, prove)?;
    println!(
        "Logical gates: entry + induction + terminal, sticky rejection, EOF sentinel catches pending, register-only zero padding (commit lane 0), each byte consumed once, unsigned remaining rank."
    );
    println!(
        "Unbounded symbolic kernel theorem: utf8_scalar <= StrictUtf8Spec >= utf8_ssse3, CheckedEquivalence Total/Conditional (flat canonical byte RAM, fixed fetch, SysV, DF=0, canonical RET); all admissible uint64 lengths/alignments, no overread, RAM preserved"
    );
    println!(
        "Manually supplied: fixture/cuts, consume schedule, rank, ABI/domain, scalar representation, strict 9-state DFA, bounded-history monitor, ContinuationInterface max_len=3 and memory layout (cursor, stack, return slot/PC, no extra reads), XMM0 history/XMM1 sticky-error projection, vector lookup decomposition and ICE vocabulary. Liveness, suffix family, compiled predicates and retained conjuncts computed, not hand-labeled."
    );
    let start = Instant::now();
    let traces = cases::traces();
    let dfa = learned.coordinator.reference().frozen();
    cases::replay(&scalar, &vector, dfa, &traces)?;
    let replay = start.elapsed();
    let start = Instant::now();
    portable::verify(&image, &scalar, &vector, dfa, &traces, &dir.0)?;
    let certify = start.elapsed();
    let start = Instant::now();
    cases::negatives(&dir.0, &scalar, &learned, &proofs, &spec, &mut s, &mut r)?;
    let negatives = start.elapsed();
    let start = Instant::now();
    learned.seal(&root)?;
    let prove = prove + start.elapsed();
    println!(
        "Wall clock: build/audit={build:?}, discovery incl. universal classifier proof={discover:?}, symbolic proof incl. DFA and vector lemmas={prove:?}, ir-eval={replay:?}, finite certification incl. rustc/export/check/hash={certify:?}, negatives={negatives:?}, total={:?}",
        total.elapsed()
    );
    println!(
        "15_simd_utf8_equivalence OK: 1 total equivalence, {} finite cert-v2 instances, 10 refuted and replayed ELF mutants",
        2 * traces.len()
    );
    Ok(())
}
