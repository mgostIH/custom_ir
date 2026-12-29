//! Machine-code proofs use only verify::script. The concrete harness uses
//! ir-eval on the same admitted bodies, not the host's CPUID or a JIT.
mod algebra;
mod image;
mod lemmas;
pub(crate) mod projection;
mod scripts;
mod stream;

use image::{DATA, Image, execute};
use ir_sdk::verify::script::*;
use std::time::Instant;

pub type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

// A proof can issue multiple queries (or fail before the first). Report
// interval counters only: delta_since retains solver-lifetime decline reasons.
fn work(delta: &SolverStats) -> String {
    format!(
        "terms={}, linear work={}, packed work={}, packed proofs={}/{}, gates={}, CDCL ticks={}, exhaustive points={}",
        delta.terms,
        delta.linear_work,
        delta.gf2_packed_work,
        delta.gf2_packed_proofs,
        delta.gf2_packed_attempts,
        delta.fresh_gates,
        delta.cdcl_ticks,
        delta.exhaustive_points
    )
}

fn vectors(fold: &Body, scalar: &Body, stream: &Body, combine: &Body) -> Result<()> {
    let powers = algebra::ladder()?;
    let data: Vec<u8> = (0..1000).map(|i| (i * 197 + 41) as u8).collect();
    // Each input ends exactly at the end of RAM; all starts are unaligned.
    let mut cases = 0;
    for seed in [0, 0x1357_9bdf, u32::MAX] {
        for n in (0..=65).chain([127, 128, 129, 192, 257, 1000]) {
            let input = &data[..n];
            let expected = algebra::checksum(seed, input);
            if n == 0 {
                assert_eq!(expected, seed);
            }
            for body in [scalar, fold] {
                let actual = execute(body, [u64::from(seed), DATA, n as u64, 0], input)?;
                assert_eq!(actual, expected, "seed={seed:08x}, n={n}");
            }
            cases += 1;
        }
    }
    for input in [
        &[][..],
        b"123456789",
        &data[..63],
        &data[..64],
        &data[..65],
        &data[..128],
        &data,
    ] {
        let n = input.len();
        let split = n / 3;
        let expected = algebra::checksum(0, input);
        if input.is_empty() {
            assert_eq!(expected, 0);
        } else if input == b"123456789" {
            assert_eq!(expected, 0xe306_9283);
        }
        let args = [0, DATA, n as u64, split as u64];
        for body in [fold, scalar, stream] {
            assert_eq!(execute(body, args, input)?, expected, "n={n}");
        }
        let a = algebra::checksum(0, &input[..split]);
        let b = algebra::checksum(0, &input[split..]);
        let suffix = &input[split..];
        let args = [u64::from(a), DATA, suffix.len() as u64, 0];
        assert_eq!(execute(fold, args, suffix)?, expected, "nonzero seed n={n}");
        let pair = [u64::from(a), u64::from(b), suffix.len() as u64, 0];
        assert_eq!(execute(combine, pair, &[])?, expected, "combine n={n}");
    }
    let (a, b) = (0x6789_abcd, 0x1357_9bdf);
    for n in [0, 1, 1 << 32, 1 << 63, u64::MAX] {
        let args = [u64::from(a), u64::from(b), n, 0];
        let expected = algebra::advance(a, n, &powers) ^ b;
        assert_eq!(execute(combine, args, &[])?, expected, "len2={n}");
    }
    println!(
        "ir-eval: {cases} unaligned scalar/fold cases (3 seeds, n=0..65,127,128,129,192,257,1000), 123456789=e3069283, streaming + combine uint64 extremes OK"
    );
    Ok(())
}

fn observer(image: &Image, body: &Body) -> Result<()> {
    let start = Instant::now();
    let mut s = scripts::solver();
    let (plan, domain) = scripts::folding(&mut s, image, body)?;
    let theorem = scripts::seal(&plan, &mut s, domain)
        .map_err(|e| format!("Factored ELF observer induction: {e}"))?;
    let bytes = theorem.canonical_json()?;
    let checked = plan.recheck(&mut s, domain, scripts::EDGES, &bytes)?;
    assert_eq!(bytes, checked.canonical_json()?);
    println!(
        "Factored ELF observer: SealedTheorem Total/Conditional, {} obligations, canonical JSON rechecked ({} bytes), {:.2?} total",
        theorem.summary().proof().obligations().len(),
        bytes.len(),
        start.elapsed()
    );
    Ok(())
}

// Refute an actual machine obligation before looking for a concrete witness.
// Timeouts, unsupported instructions and unreachable cuts are not rejections.
fn negatives(cases: &[(&str, usize, &str)]) -> Result<Vec<String>> {
    let mut rejected = Vec::new();
    for &(name, n, clause) in cases {
        let start = Instant::now();
        let image = Image::build(Some(name))?;
        let body = image.lift("crc32c_fold")?;
        let mut s = scripts::solver();
        let (plan, domain) = scripts::folding(&mut s, &image, &body)?;
        let error = plan
            .check(&mut s, domain, scripts::EDGES)
            .expect_err("corrupt machine code");
        let CheckError::Kernel(Error::Diagnostic(d)) = error else {
            return Err(error.into());
        };
        assert_eq!(d.clause, clause, "{d}");
        assert!(!d.values.is_empty());
        // A refuted cut need not be reachable. Independently run a concrete
        // entry witness through the interpreter, including the actual RET.
        let input: Vec<u8> = (0..n).map(|i| (197 * i + 41) as u8).collect();
        let expected = algebra::checksum(0, &input);
        let actual = execute(&body, [0, DATA, n as u64, 0], &input)?;
        assert_ne!(actual, expected);
        println!(
            "{name}: rejected ({clause}); ir-eval witness n={n}, got {actual:08x}, expected {expected:08x}, {:.2?}",
            start.elapsed()
        );
        rejected.push(d.clause.clone());
    }
    Ok(rejected)
}

pub fn run() -> Result<Vec<String>> {
    let start = Instant::now();
    let image = Image::build(None)?;
    let fold = image.lift("crc32c_fold")?;
    let scalar = image.lift("crc32c_scalar")?;
    let stream = image.lift("crc32c_stream")?;
    let combine = image.lift("crc32_combine")?;
    vectors(&fold, &scalar, &stream, &combine)?;
    stream::prove(&image, &scalar, &fold)?;
    let show = |name: &str, result: Result<SealedTheorem>| -> Result<()> {
        let proof = result.map_err(|e| format!("{name}: {e}"))?;
        println!(
            "{name}: SealedTheorem {:?}/{:?}",
            proof.summary().termination(),
            proof.summary().scope()
        );
        Ok(())
    };
    show(
        "crc32_combine (uint64_t len2)",
        scripts::combine(&image, &combine),
    )?;
    show(
        "streaming concatenation (crc32c_stream)",
        scripts::streaming(&image, &stream),
    )?;
    show(
        "single-bit detection (all N, all positions) (crc32c_scalar)",
        scripts::detection(&image, &scalar),
    )?;
    // Keep the independent R94 original-IR checks and receipt round trip.
    projection::prove_barrett()?;
    observer(&image, &fold)?;
    projection::reject_bad_column()?;
    lemmas::reject_polynomial()?;
    let original = negatives(&[
        ("WRONG_CONSTANT", 128, "lane transition"),
        ("WRONG_SELECTOR", 128, "lane transition"),
        ("WRONG_TAIL", 65, "all bytes consumed"),
    ])?;
    let extra = negatives(&[
        ("WRONG_SEED", 64, "lane transition"),
        ("WRONG_PACKING", 128, "lane transition"),
        ("WRONG_LANE_ORDER", 64, "scalar state"),
        ("WRONG_BARRETT", 64, "scalar state"),
        ("WRONG_COMPLEMENT", 0, "complemented observer state"),
        ("DUPLICATE_BYTE", 1, "scalar state"),
        ("WRONG_LENGTH", 128, "cursor"),
    ])?;
    println!(
        "W3-CRC: 2 total equivalences; {} expected failed proof attempts ({} ELF + polynomial + projection column); {:.2?} total",
        original.len() + extra.len() + 2,
        original.len() + extra.len(),
        start.elapsed()
    );
    Ok(original)
}
