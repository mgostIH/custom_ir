use super::{Result, algebra, image::Image, projection};
use ir_sdk::verify::script::*;

// Counts CFG edges in one induction proof, NOT bytes or loop iterations.
pub(super) const EDGES: usize = 512;
pub(super) const TICKS: u64 = 8_000_000_000;

pub(super) fn solver() -> Solver {
    let mut solver = Solver::new();
    solver.set_tick_limit(Some(TICKS));
    solver
}

fn low(s: &mut Terms, state: &State, reg: X86Reg) -> Result<Term> {
    Ok(s.extract(state.reg(reg.id())?, 31, 0))
}

fn stack(s: &mut Terms, plan: &mut ProofPlan<'_>, buffers: &[Slice]) -> Result<Term> {
    let layout = plan.sysv_layout(s, 0, buffers)?;
    let ret = plan.canonical_return_token(s)?;
    plan.ensure_stack_return(s)?;
    Ok(s.and2(layout, ret))
}

fn start<'a>(s: &mut Terms, body: &'a Body, result_label: &str) -> Result<(ProofPlan<'a>, Term)> {
    let mut plan = ProofPlan::new(s, body)?;
    let base = plan.entry().reg(X86Reg::RSI.id())?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let seed = low(s, plan.entry(), X86Reg::RDI)?;
    let raw = s.bvnot(seed);
    let zero = s.bv_zero(64);
    let input = plan.slice(s, base, n)?;
    plan.reads(input)
        .ghost(s, "raw", raw)?
        .ghost(s, "seen", zero)?;
    let domain = stack(s, &mut plan, &[input])?;
    let consumed = plan.exit().ghost("seen")?;
    let expected = s.bvnot(plan.exit().ghost("raw")?);
    let result = s.zext(expected, 32);
    let actual = plan.exit().reg(X86Reg::RAX.id())?;
    plan.ensures("all bytes consumed", s.eq(consumed, n))?
        .ensures(result_label, s.eq(actual, result))?;
    Ok((plan, domain))
}

fn head<'p>(
    s: &mut Terms,
    plan: &'p mut ProofPlan<'_>,
    block: BlockId,
    phase: u128,
) -> Result<Point<'p>> {
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let mut head = plan.cut(s, block)?;
    let current_sp = head.state().reg(X86Reg::RSP.id())?;
    let i = head.state().reg(X86Reg::RCX.id())?;
    let seen = head.state().ghost("seen")?;
    let length = Unsigned::word(s, n)?;
    let used = Unsigned::word(s, i)?;
    head.assert("SP", s.eq(sp, current_sp))?
        .assert("cursor", s.eq(i, seen))?
        .assert("prefix in range", s.bvule(i, n))?
        .decreases([length.minus(s, used)?, Unsigned::constant(s, phase)]);
    Ok(head)
}

fn scalar_invariant(s: &mut Terms, head: &mut Point<'_>) -> Result<()> {
    let crc = low(s, head.state(), X86Reg::RAX)?;
    let raw = head.state().ghost("raw")?;
    head.assert("scalar state", s.eq(crc, raw))?;
    Ok(())
}

// At a tick the machine has already read its byte; the reference uses the
// immutable entry slice at the cursor proved equal to its own count.
fn tick(s: &mut Terms, point: &mut Point<'_>) -> Result<Term> {
    let state = point.state();
    let i = state.ghost("seen")?;
    let n = state.reg(X86Reg::RDX.id())?;
    let cursor = state.reg(X86Reg::RCX.id())?;
    let addr = s.bvadd(state.reg(X86Reg::RSI.id())?, cursor);
    let octet = s.select(state.ram(), addr);
    let next = algebra::byte(s, state.ghost("raw")?, octet);
    let one = s.bv_u64(1, 64);
    let end = s.bvadd(i, one);
    point
        .assert("byte cursor", s.eq(cursor, i))?
        .assert("byte in range", s.bvult(i, n))?
        .update(0, "raw", next)?
        .update(0, "seen", end)?;
    Ok(octet)
}

fn lanes(state: &State) -> Result<projection::Lanes> {
    Ok([
        state.reg(X86Reg::XMM0.id())?,
        state.reg(X86Reg::XMM1.id())?,
        state.reg(X86Reg::XMM2.id())?,
        state.reg(X86Reg::XMM3.id())?,
    ])
}

// Check all 512 lane bits, not just their 32-bit image. At a transfer site
// this is an obligation again: the header must not clobber any lane.
fn projected(s: &mut Terms, point: &mut Point<'_>) -> Result<()> {
    let packed = projection::pack(s, lanes(point.state())?);
    let expected = point.state().ghost("lanes")?;
    point.assert("lane transition", s.eq(expected, packed))?;
    Ok(())
}

fn chunk(s: &mut Terms, point: &mut Point<'_>, initial: bool) -> Result<()> {
    if !initial {
        projected(s, point)?;
    }
    let state = point.state();
    let i = state.ghost("seen")?;
    let n = state.reg(X86Reg::RDX.id())?;
    let cursor = state.reg(X86Reg::RCX.id())?;
    let start = s.bvadd(state.reg(X86Reg::RSI.id())?, cursor);
    // Keep the 16-byte addressing and packing of each load. Congruent
    // selects then share a term without requiring an array theory lemma.
    let mut data = [s.bv_zero(128); 4];
    for (index, slot) in data.iter_mut().enumerate() {
        let offset = s.bv_u64(index as u64 * 16, 64);
        let lane = s.bvadd(start, offset);
        let mut word = s.select(state.ram(), lane);
        for j in 1..16 {
            let delta = s.bv_u64(j, 64);
            let address = s.bvadd(lane, delta);
            let octet = s.select(state.ram(), address);
            word = s.concat(octet, word);
        }
        *slot = word;
    }
    // Initiation uses the raw seed; subsequent blocks advance the old lanes.
    // The checked statement here concerns this factored transition, not H_64.
    let advanced = if initial {
        let seed = s.zext(state.ghost("raw")?, 96);
        data[0] = s.bvxor(data[0], seed);
        data
    } else {
        projection::step(s, lanes(state)?, data)?
    };
    let packed = projection::pack(s, advanced);
    let size = s.bv_u64(64, 64);
    let remaining = s.bvsub(n, i);
    let end = s.bvadd(i, size);
    point
        .assert("block cursor", s.eq(cursor, i))?
        .assert("full block", s.bvuge(remaining, size))?
        .update(0, "lanes", packed)?
        .update(0, "seen", end)?;
    Ok(())
}

pub(super) fn folding<'a>(
    s: &mut Terms,
    image: &Image,
    body: &'a Body,
) -> Result<(ProofPlan<'a>, Term)> {
    let (mut plan, domain) = start(s, body, "complemented observer state")?;
    let empty = s.bv_zero(512);
    plan.ghost(s, "lanes", empty)?;
    let block = |label| image.block(body, label);
    for (name, initial) in [("init64", true), ("fold64", false)] {
        let mut point = plan.point(s, block(name)?)?;
        chunk(s, &mut point, initial)?;
    }
    let mut fold = head(s, &mut plan, block("fold_head")?, 2)?;
    projected(s, &mut fold)?;
    let mut collapse = head(s, &mut plan, block("collapse")?, 1)?;
    projected(s, &mut collapse)?;
    let reduced = projection::compact(s, lanes(collapse.state())?)?;
    collapse.update(0, "raw", reduced)?;
    let mut tail = head(s, &mut plan, block("tail_head")?, 0)?;
    scalar_invariant(s, &mut tail)?;
    let mut body = plan.point(s, block("tail_tick")?)?;
    tick(s, &mut body)?;
    Ok((plan, domain))
}

pub(super) fn seal(plan: &ProofPlan<'_>, s: &mut Solver, domain: Term) -> Result<SealedTheorem> {
    let proof = plan.check(s, domain, EDGES)?;
    proof
        .summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    let cert = proof.certificate();
    assert!(cert.subjects[&cert.root].image.is_some());
    Ok(proof)
}

// The first differing byte is identified by the full 64-bit byte index and
// a separate three-bit lane: never multiply a possibly large N by eight.
pub(super) fn detection(image: &Image, body: &Body) -> Result<SealedTheorem> {
    let mut s = solver();
    let (mut plan, domain) = start(&mut s, body, "complemented CRC32C")?;
    let position = plan.entry().reg(X86Reg::R9.id())?;
    let lane = s.extract(plan.entry().reg(X86Reg::R10.id())?, 2, 0);
    let lane = s.zext(lane, 5);
    let one = s.bv_u64(1, 8);
    let mask = s.bvshl(one, lane);
    let initial = plan.entry().ghost("raw")?;
    plan.ghost(&mut s, "flipped", initial)?;
    let mut cut = head(&mut s, &mut plan, image.block(body, "scalar_head")?, 0)?;
    scalar_invariant(&mut s, &mut cut)?;
    let state = cut.state();
    let before = s.bvule(state.ghost("seen")?, position);
    let equal = s.eq(state.ghost("raw")?, state.ghost("flipped")?);
    cut.assert("equal iff flip is still ahead", s.eq(before, equal))?;
    let mut next = plan.point(&mut s, image.block(body, "scalar_tick")?)?;
    let octet = tick(&mut s, &mut next)?;
    let changed = s.bvxor(octet, mask);
    let here = s.eq(position, next.state().ghost("seen")?);
    let input = s.ite(here, changed, octet);
    let flipped = algebra::byte(&mut s, next.state().ghost("flipped")?, input);
    next.update(0, "flipped", flipped)?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let inside = s.bvult(position, n);
    let altered = s.bvnot(plan.exit().ghost("flipped")?);
    let result = low(&mut s, plan.exit(), X86Reg::RAX)?;
    let equal = s.eq(altered, result);
    let changed = s.not(equal);
    plan.ensures("every single-bit error detected", s.eq(inside, changed))?;
    seal(&plan, &mut s, domain)
}

// A and B partition the original buffer at an arbitrary split. The machine
// complements and restarts at the split, but `raw` never stops or restarts.
// Simultaneously derive the external-checksum formula T^|B| CRC(A) xor CRC(B).
pub(super) fn streaming(
    image: &Image,
    body: &Body,
    checker: &super::Standalone,
) -> Result<SealedTheorem> {
    let mut s = solver();
    let (mut plan, layout) = start(&mut s, body, "complemented CRC32C")?;
    let split = plan.entry().reg(X86Reg::RCX.id())?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let valid = s.bvule(split, n);
    let domain = s.and2(valid, layout);
    let init = s.bv_ones(32);
    let zero = s.bv_zero(32);
    plan.ghost(&mut s, "B", init)?
        .ghost(&mut s, "shift", zero)?;
    let mut a = head(&mut s, &mut plan, image.block(body, "a_head")?, 1)?;
    scalar_invariant(&mut s, &mut a)?;
    let state = a.state();
    let bound = s.bvule(state.ghost("seen")?, split);
    let stop = s.eq(state.reg(X86Reg::R9.id())?, split);
    let empty = s.eq(state.ghost("B")?, init);
    a.assert("prefix", bound)?
        .assert("split", stop)?
        .assert("empty suffix", empty)?;
    let mut at = plan.point(&mut s, image.block(body, "a_tick")?)?;
    tick(&mut s, &mut at)?;
    let mut restart = plan.point(&mut s, image.block(body, "restart")?)?;
    let checksum_a = low(&mut s, restart.state(), X86Reg::RAX)?;
    let expected = s.bvnot(restart.state().ghost("raw")?);
    let at_split = s.eq(restart.state().ghost("seen")?, split);
    restart
        .assert("exact boundary", at_split)?
        .assert("U(seed,A)", s.eq(checksum_a, expected))?
        .update(0, "shift", checksum_a)?;
    let mut b = head(&mut s, &mut plan, image.block(body, "b_head")?, 0)?;
    scalar_invariant(&mut s, &mut b)?;
    let state = b.state();
    let bound = s.bvuge(state.ghost("seen")?, split);
    let combined = s.bvxor(state.ghost("B")?, state.ghost("shift")?);
    let invariant = s.eq(state.ghost("raw")?, combined);
    b.assert("suffix", bound)?
        .assert("suffix transport", invariant)?;
    let mut bt = plan.point(&mut s, image.block(body, "b_tick")?)?;
    let octet = tick(&mut s, &mut bt)?;
    let next = algebra::byte(&mut s, bt.state().ghost("B")?, octet);
    let zero = s.bv_zero(8);
    let shifted = algebra::byte(&mut s, bt.state().ghost("shift")?, zero);
    bt.update(0, "B", next)?.update(0, "shift", shifted)?;
    let suffix = s.bvnot(plan.exit().ghost("B")?);
    let combined = s.bvxor(plan.exit().ghost("shift")?, suffix);
    let actual = low(&mut s, plan.exit(), X86Reg::RAX)?;
    plan.ensures(
        "U(U(seed,A),B) = T^len2 U(seed,A) xor U(0,B)",
        s.eq(actual, combined),
    )?;
    certify("crc32c_stream", image, checker, &plan, &mut s, domain)
}

fn certify(
    name: &str,
    image: &Image,
    checker: &super::Standalone,
    plan: &ProofPlan<'_>,
    s: &mut Solver,
    domain: Term,
) -> Result<SealedTheorem> {
    let start = std::time::Instant::now();
    let proof = seal(plan, s, domain)?;
    checker.gate(name, start.elapsed(), || {
        super::symbolic::procedure(
            s,
            proof.summary(),
            &image.file,
            super::symbolic::LratProfile::RupOnly,
        )
    })?;
    Ok(proof)
}

// Exponentiation by squaring in the compact matrix basis checked in ladder().
// `left`, `power`, and `remaining` run the reference on their own state;
// the proof checks both machine paths and strict descent of uint64_t len2.
pub(super) fn combine(
    image: &Image,
    body: &Body,
    checker: &super::Standalone,
) -> Result<SealedTheorem> {
    let mut s = solver();
    let mut plan = ProofPlan::new(&mut s, body)?;
    let domain = stack(&mut s, &mut plan, &[])?;
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let left = low(&mut s, plan.entry(), X86Reg::RDI)?;
    let right = low(&mut s, plan.entry(), X86Reg::RSI)?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let initial = s.bv_u64(u64::from(algebra::FIRST_POWER), 32);
    plan.ghost(&mut s, "left", left)?
        .ghost(&mut s, "power", initial)?
        .ghost(&mut s, "remaining", n)?;
    let mut cut = plan.cut(&mut s, image.block(body, "combine_head")?)?;
    let state = cut.state();
    let acc = low(&mut s, state, X86Reg::RAX)?;
    let factor = low(&mut s, state, X86Reg::RCX)?;
    let remaining = state.reg(X86Reg::RDX.id())?;
    let intact = s.eq(sp, state.reg(X86Reg::RSP.id())?);
    let count = s.eq(remaining, state.ghost("remaining")?);
    let power = s.eq(factor, state.ghost("power")?);
    let crc = s.eq(acc, state.ghost("left")?);
    cut.assert("SP", intact)?
        .assert("unprocessed bits", count)?
        .assert("matrix power", power)?
        .assert("selected powers", crc)?
        .decreases([Unsigned::word(&mut s, remaining)?]);
    let mut step = plan.point(&mut s, image.block(body, "combine_step")?)?;
    let n = step.state().ghost("remaining")?;
    let p = low(&mut s, step.state(), X86Reg::RCX)?;
    let a = low(&mut s, step.state(), X86Reg::RAX)?;
    let power = s.eq(p, step.state().ghost("power")?);
    let left = s.eq(a, step.state().ghost("left")?);
    step.assert("pre-square factor", power)?
        .assert("pre-product CRC", left)?;
    let digit = s.extract(n, 0, 0);
    let one = s.bv_u64(1, 1);
    let odd = s.eq(digit, one);
    let product = algebra::multiply(&mut s, a, p);
    let selected = s.ite(odd, product, a);
    let square = algebra::multiply(&mut s, p, p);
    let one = s.bv_u64(1, 64);
    let half = s.bvlshr(n, one);
    step.update(0, "left", selected)?
        .update(0, "power", square)?
        .update(0, "remaining", half)?;
    let zero = s.bv_zero(64);
    let consumed = s.eq(plan.exit().ghost("remaining")?, zero);
    let expected = s.bvxor(plan.exit().ghost("left")?, right);
    let output = s.zext(expected, 32);
    let result = plan.exit().reg(X86Reg::RAX.id())?;
    plan.ensures("all length bits consumed", consumed)?
        .ensures("T^len2 crc1 xor crc2", s.eq(result, output))?;
    certify("crc32_combine", image, checker, &plan, &mut s, domain)
}
