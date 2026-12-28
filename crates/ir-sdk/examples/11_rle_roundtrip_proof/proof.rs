#[path = "encoder.rs"]
mod encoder;
#[path = "image.rs"]
mod image;

use image::Image;
use ir_sdk::verify::script::*;
use std::time::Instant;

pub type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
const EDGES: usize = 512;
const REPLAY_STEPS: usize = 100_000;

// Per SAT query, never a bound on the number of machine loop iterations.
fn solver() -> Solver {
    let mut s = Solver::new();
    s.set_tick_limit(Some(4_000_000_000));
    s
}

fn seal(name: &str, s: &mut Solver, plan: &ProofPlan<'_>, domain: Term) -> Result<SealedTheorem> {
    let start = Instant::now();
    let theorem = plan
        .check_with_replay(s, domain, EDGES, REPLAY_STEPS)
        .map_err(|e| format!("{name}: {e}"))?;
    let summary = theorem.summary();
    summary.require(TerminationStatus::Total, Scope::Conditional)?;
    let json = theorem.canonical_json()?;
    let cert = theorem.certificate();
    assert!(cert.subjects[&cert.root].image.is_some());
    let again = plan.recheck(s, domain, EDGES, &json)?;
    assert_eq!(json, again.canonical_json()?);
    // Digest for display only. Authority comes from the live check above.
    let digest = arch_common::hex_bytes(&arch_common::sha256::digest(&json));
    println!(
        "{name} @ {:#x}: SealedTheorem {:?}/{:?} (rechecked, {:.2?})",
        summary.address().pc,
        summary.termination(),
        summary.scope(),
        start.elapsed()
    );
    println!("  {}: {} bytes, SHA-256 {digest}", cert.profile, json.len());
    Ok(theorem)
}

// Cut locations refer to instructions in the compiler's register allocation,
// not to linker addresses or to the lifter's numbering of trap/flow blocks.
fn instruction(body: &Body, bytes: &[u8]) -> Result<BlockId, Error> {
    let code = body.program().machine_body().ok_or(Error::AbiMismatch)?;
    let mut matching = code.provenance.iter().filter_map(|(&site, bundle)| {
        let Site::Inst(block, 0) = site else {
            return None;
        };
        let origin = code.provenance.origin(site).machine()?;
        (origin.original_local_site == Site::Inst(BlockId(0), 0)
            && bundle.first()?.bytes.as_ref() == bytes)
            .then_some(block)
    });
    let missing = || {
        Error::Unsupported(format!(
            "expected one {bytes:02x?} instruction (proof uses x86-64 GCC 16 allocation)"
        ))
    };
    let block = matching.next().ok_or_else(missing)?;
    if matching.next().is_some() {
        return Err(missing());
    }
    Ok(block)
}

struct Domain {
    requested: Term,
    without_disjoint: Term,
}

fn layout(s: &mut Terms, plan: &mut ProofPlan<'_>, spans: &[Slice]) -> Result<Domain, Error> {
    let (src, writes) = spans.split_first().ok_or(Error::InvalidTerm)?;
    plan.reads(*src);
    for &span in writes {
        plan.modifies(span);
    }
    let separate = plan.disjoint(s, spans)?;
    let stack = plan.sysv_layout(s, 0, spans)?;
    let token = plan.canonical_return_token(s)?;
    plan.ensure_stack_return(s)?;
    let frame = frame_outside(s, "frame", plan.entry().ram(), plan.exit().ram(), writes)?;
    plan.for_all(frame)?;
    let without_disjoint = s.and2(stack, token);
    let requested = s.and2(without_disjoint, separate);
    Ok(Domain {
        requested,
        without_disjoint,
    })
}

fn remaining(s: &mut Terms, n: Term, i: Term) -> Result<Unsigned, Error> {
    let used = Unsigned::word(s, i)?;
    Unsigned::word(s, n)?.minus(s, used)
}

fn copy<'a>(s: &mut Terms, body: &'a Body, mutant: bool) -> Result<(ProofPlan<'a>, Term), Error> {
    let mut plan = ProofPlan::new(s, body)?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let src = plan.slice(s, plan.entry().reg(X86Reg::RSI.id())?, n)?;
    let dst = plan.slice(s, plan.entry().reg(X86Reg::RDI.id())?, n)?;
    let snap: Snapshot = src.snapshot();
    let domain = layout(s, &mut plan, &[src, dst])?.requested;
    // GCC: cmp rax,rdx; jb copy (the mutant saves n in rcx).
    let head = instruction(body, &[0x48, 0x39, if mutant { 0xc8 } else { 0xd0 }])?;
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let mut cut = plan.cut(s, head)?;
    let i = cut.state().reg(X86Reg::RAX.id())?;
    if mutant {
        cut.assert("saved length", s.eq(cut.state().reg(X86Reg::RCX.id())?, n))?;
    }
    let prefix = bytes_eq(s, "copied prefix", cut.state().ram(), dst, snap, i)?;
    let stack_ok = s.eq(cut.state().reg(X86Reg::RSP.id())?, sp);
    cut.assert("cursor", s.bvule(i, n))?
        .assert("stack pointer", stack_ok)?
        .for_all(prefix)?
        .decreases([remaining(s, n, i)?]);
    plan.for_all(bytes_eq(s, "copied", plan.exit().ram(), dst, snap, n)?)?;
    Ok((plan, domain))
}

fn replay(
    name: &str,
    s: &mut Solver,
    plan: &ProofPlan<'_>,
    domain: Term,
    clause: &str,
) -> Result<()> {
    let error = plan
        .check_with_replay(s, domain, EDGES, REPLAY_STEPS)
        .expect_err("mutant must be rejected");
    if let CheckError::Kernel(Error::Diagnostic(d)) = &error
        && d.classification == Classification::EntryReplayedCounterexample
        && let Some(w) = &d.replay
        && w.clause == clause
        && w.trap.is_none()
    {
        let index = w
            .index
            .as_ref()
            .map(|j| format!(", j={j}"))
            .unwrap_or_default();
        println!(
            "{name}: {:?}, {} (bb{}{index})",
            d.classification, w.clause, w.block.0
        );
        return Ok(());
    }
    Err(format!("{name}: expected entry replay of {clause}, got {error}").into())
}

fn corrupt_copy() -> Result<()> {
    let body = Image::compile(Some("CORRUPT_COPY"))?.body("my_memcpy")?;
    let mut s = solver();
    let (plan, domain) = copy(&mut s, &body, true)?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let one = s.bv_u64(1, 64);
    let at_one = s.eq(n, one);
    let requested = s.and2(domain, at_one);
    replay("corrupt copy (N=1)", &mut s, &plan, requested, "copied")
}

pub fn run() -> Result<[SealedTheorem; 3]> {
    let start = Instant::now();
    let image = Image::compile(None)?;
    println!("SysV, valid disjoint slices, canonical return token; symbolic N including zero");
    println!(
        "Canonical48: Slice::valid() requires each buffer to fit in one 2^47-byte canonical half"
    );
    let body = image.body("my_memcpy")?;
    let mut s = solver();
    let (plan, domain) = copy(&mut s, &body, false)?;
    let copied = seal("my_memcpy", &mut s, &plan, domain)?;
    corrupt_copy()?;
    println!("RLE: N <= SIZE_MAX / 2, tmp capacity 2*N, output capacity N");
    println!("  A valid 2*N scratch slice therefore implies N <= 2^46, not an added length cap");
    let mut arena = solver();
    let enc = encoder::check(&mut arena, &image)?;
    encoder::call_boundary(&mut arena, &image, &enc)?;
    let decoded = encoder::roundtrip(&image)?;
    encoder::negatives()?;
    for premise in decoded.summary().assumptions() {
        println!("premise: {premise}");
    }
    println!(
        "11_rle_roundtrip_proof: copy, encode and inlined roundtrip checked in {:.2?}",
        start.elapsed()
    );
    Ok([copied, enc, decoded])
}
