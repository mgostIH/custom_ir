#[path = "encoder.rs"]
mod encoder;
#[path = "image.rs"]
mod image;
#[path = "wrapper.rs"]
mod wrapper;

use image::Image;
// Use the same live kernel and theorem issuer as the SDK: ProofPlan does not
// yet expose structured entry contracts or import/export call bindings.
use ir_sat::proof::{
    Procedure, RawSort, Solver,
    export_v2::symbolic::{self, Standalone},
};
use ir_sdk::verify::script::{
    BlockId, Body, Classification, Error, Register, Scope, Slice, Snapshot, Term,
    TerminationStatus, Terms, Unsigned, X86Reg, bytes_eq,
};
use ir_workbench::claim::script::{self, Error as CheckError, SealedTheorem};
use std::time::Instant;

pub type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
const EDGES: usize = 512;
const REPLAY_STEPS: usize = 100_000;

// Per SAT query, never a bound on the number of machine loop iterations.
fn solver() -> Solver {
    let mut s = Solver::new();
    s.set_tick_limit(Some(16_000_000_000));
    s
}

fn seal(
    name: &str,
    image: &Image,
    checker: &Standalone,
    s: &mut Solver,
    plan: &Procedure<'_>,
    domain: Term,
) -> Result<SealedTheorem> {
    let start = Instant::now();
    let theorem = script::check_with_replay(s, domain, plan, EDGES, REPLAY_STEPS)
        .map_err(|e| format!("{name}: {e}"))?;
    let summary = theorem.summary();
    summary.require(TerminationStatus::Total, Scope::Conditional)?;
    let prove = start.elapsed();
    let file = image.text()?;
    checker.gate(name, prove, || {
        symbolic::procedure(s, summary, file, symbolic::LratProfile::RupOnly)
    })?;
    let json = theorem.canonical_json()?;
    let cert = theorem.certificate();
    assert!(cert.subjects[&cert.root].image.is_some());
    // Keep the historical comparison digest, not a second proof path.
    let digest = arch_common::hex_bytes(&arch_common::sha256::digest(&json));
    println!(
        "{name} @ {:#x}: SealedTheorem {:?}/{:?} (including standalone replay, {:.2?})",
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
    body.unique_instruction_block(bytes).map_err(|mut error| {
        if let Error::Unsupported(message) = &mut error {
            message.push_str(" (proof uses x86-64 GCC 16 allocation)");
        }
        error
    })
}

struct Domain {
    requested: Term,
    without_disjoint: Term,
    stack: Slice,
    stack_entry: Term,
    buffers_apart: Term,
}

fn array(width: u16) -> Result<RawSort, Error> {
    use std::num::NonZeroU16;
    Ok(RawSort::Array {
        index: NonZeroU16::new(64).ok_or(Error::InvalidTerm)?.try_into()?,
        value: NonZeroU16::new(width).ok_or(Error::InvalidTerm)?,
    })
}

fn slice(s: &mut Terms, plan: &Procedure<'_>, reg: X86Reg, len: Term) -> Result<Slice, Error> {
    let base = plan.entry().reg(reg.id())?;
    Slice::new(s, plan.target(), plan.entry().ram(), base, len)
}

fn token(s: &mut Terms, ram: Term, sp: Term) -> Term {
    let mut word = s.select(ram, sp);
    for i in 1..8 {
        let offset = s.bv_u64(i, 64);
        let at = s.bvadd(sp, offset);
        let byte = s.select(ram, at);
        word = s.concat(byte, word);
    }
    word
}

// GCC saves RBX at S-8 and spills m at S-16. The unused eight-byte hole
// above the two CALLs' shared token slot is not a modification permission.
const FRAME: u64 = 32;

fn layout(
    s: &mut Terms,
    plan: &mut Procedure<'_>,
    spans: &[Slice],
    depth: u64,
) -> Result<Domain, Error> {
    let (src, writes) = spans.split_first().ok_or(Error::InvalidTerm)?;
    plan.layout.reads.push(*src);
    plan.layout.modifies.extend_from_slice(writes);
    let abi = plan.target().abi();
    let ram = plan.entry().ram();
    let sp = plan.entry().reg(abi.stack_pointer)?;
    let bytes = s.bv_u64(depth, 64);
    let bottom = s.bvsub(sp, bytes);
    let extent = s.bv_u64(depth + 8, 64);
    let stack = Slice::new(s, plan.target(), ram, bottom, extent)?;
    let nine = s.bv_u64(9, 64);
    let pop = slice(s, plan, X86Reg::RSP, nine)?;
    let fits = s.bvuge(sp, bytes);
    let low = s.extract(sp, 3, 0);
    let eight = s.bv_u64(8, 4);
    let aligned = s.eq(low, eight);
    let pc = token(s, ram, sp);
    let lo = s.extract(pc, 47, 0);
    let canonical = s.sext(lo, 16);
    let valid_pc = s.eq(pc, canonical);
    let stack_entry = s.and(&[stack.valid(), pop.valid(), fits, aligned, valid_pc]);
    let mut without_disjoint = stack_entry;
    let mut separate = s.tt();
    for (i, &span) in spans.iter().enumerate() {
        let away = stack.disjoint(s, span)?;
        without_disjoint = s.and2(without_disjoint, away);
        plan.layout.disjoint.push((stack, span));
        for &prior in &spans[..i] {
            let apart = prior.disjoint(s, span)?;
            separate = s.and2(separate, apart);
            plan.layout.disjoint.push((prior, span));
        }
    }
    plan.layout.reads.push(stack);
    assert!(depth == 0 || depth >= 16);
    if depth != 0 {
        for (offset, size) in [(16, 16), (depth, 8)] {
            let dist = s.bv_u64(offset, 64);
            let at = s.bvsub(sp, dist);
            let len = s.bv_u64(size, 64);
            let writable = Slice::new(s, plan.target(), ram, at, len)?;
            plan.layout.modifies.push(writable);
        }
    }
    plan.ensure_stack_return(s)?;
    for reg in abi
        .callee_saved
        .iter()
        .copied()
        .chain([X86Reg::DF.id(), X86Reg::MXCSR.id()])
    {
        if reg != abi.stack_pointer {
            let same = s.eq(plan.entry().reg(reg)?, plan.exit().reg(reg)?);
            plan.ensures.assert(format!("preserve reg {}", reg.0), same);
        }
    }
    // Native induction adds its full physical @proof/frame at every cut,
    // call consequence and normal exit over exactly layout.modifies.
    let requested = s.and2(without_disjoint, separate);
    plan.requires = requested;
    Ok(Domain {
        requested,
        without_disjoint,
        stack,
        stack_entry,
        buffers_apart: separate,
    })
}

fn remaining(s: &mut Terms, n: Term, i: Term) -> Result<Unsigned, Error> {
    let used = Unsigned::word(s, i)?;
    Unsigned::word(s, n)?.minus(s, used)
}

fn copy<'a>(s: &mut Terms, body: &'a Body, mutant: bool) -> Result<(Procedure<'a>, Term), Error> {
    let mut plan = Procedure::new(s, body.program())?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let src = slice(s, &plan, X86Reg::RSI, n)?;
    let dst = slice(s, &plan, X86Reg::RDI, n)?;
    let snap: Snapshot = src.snapshot();
    let domain = layout(s, &mut plan, &[src, dst], 0)?.requested;
    // GCC: cmp rax,rdx; jb copy (the mutant saves n in rcx).
    let head = instruction(body, &[0x48, 0x39, if mutant { 0xc8 } else { 0xd0 }])?;
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let cut = plan.cut(s, head)?;
    let i = cut.state().reg(X86Reg::RAX.id())?;
    if mutant {
        cut.clauses
            .assert("saved length", s.eq(cut.state().reg(X86Reg::RCX.id())?, n));
    }
    let prefix = bytes_eq(s, "copied prefix", cut.state().ram(), dst, snap, i)?;
    let stack_ok = s.eq(cut.state().reg(X86Reg::RSP.id())?, sp);
    cut.clauses.assert("cursor", s.bvule(i, n));
    cut.clauses.assert("stack pointer", stack_ok);
    cut.clauses.for_all(prefix);
    cut.rank.push(remaining(s, n, i)?);
    plan.ensures
        .for_all(bytes_eq(s, "copied", plan.exit().ram(), dst, snap, n)?);
    Ok((plan, domain))
}

fn replay(
    name: &str,
    s: &mut Solver,
    plan: &Procedure<'_>,
    domain: Term,
    clause: &str,
) -> Result<()> {
    let error = script::check_with_replay(s, domain, plan, EDGES, REPLAY_STEPS)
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
    let checker = Standalone::build()?;
    let copied = seal("my_memcpy", &image, &checker, &mut s, &plan, domain)?;
    corrupt_copy()?;
    println!("RLE: N <= SIZE_MAX / 2, tmp capacity 2*N, output capacity N");
    println!("  A valid 2*N scratch slice therefore implies N <= 2^46, not an added length cap");
    let mut arena = solver();
    let enc = encoder::check(&mut arena, &image, &checker)?;
    let (dec, prove) = encoder::standalone(&mut arena, &image)?;
    wrapper::check(&mut arena, &image, enc.summary(), &dec, &checker)?;
    let file = image.text()?;
    checker.gate("rle_decode", prove, || {
        symbolic::procedure(&arena, &dec, file, symbolic::LratProfile::RupOnly)
    })?;
    let decoded = encoder::roundtrip(&image, &checker)?;
    encoder::negatives()?;
    for premise in decoded.summary().assumptions() {
        println!("premise: {premise}");
    }
    println!(
        "11_rle_roundtrip_proof OK: copy, encoder, standalone decoder, two-call and independent inline roundtrips; prove, export and standalone checks in {:.2?}",
        start.elapsed()
    );
    Ok([copied, enc, decoded])
}
