use super::{Domain, Image, Result, instruction, layout, remaining, replay, seal, solver};
use ir_sdk::verify::script::*;

#[path = "decoder.rs"]
mod decoder;

#[derive(Clone, Copy)]
struct Buffers {
    src: Slice,
    tmp: Slice,
    sp: Term,
    out: Option<Slice>,
}

/// The two nested quantifiers need only one fresh index: high 64 bits for
/// the run and low 8 for an offset. The final partial run has no stores yet.
fn encoding(
    s: &mut Terms,
    state: &State,
    buffers: Buffers,
    active: Option<(Term, Term)>,
) -> Result<Universal, Error> {
    let p = state.ghosts().map(s, "P")?;
    let k = state.ghost("k")?;
    let one = s.bv_u64(1, 64);
    let runs = if active.is_some() { s.bvadd(k, one) } else { k };
    let zero = s.bv_zero(8);
    let hi = s.concat(runs, zero);
    let lo = s.bv_zero(72);
    let tmp = buffers.tmp.at(s, state.ram())?;
    let input = buffers.src.snapshot();
    forall(s, "encoded runs", lo, hi, |s, jd| {
        let j = s.extract(jd, 71, 8);
        let d = s.extract(jd, 7, 0);
        let d = s.zext(d, 56);
        let start = p.select(s, j)?;
        let next = s.bvadd(j, one);
        let end = p.select(s, next)?;
        let source_index = s.bvadd(start, d);
        let source = input.read_byte(s, source_index)?;
        let count_at = s.bvadd(j, j);
        let value_at = s.bvadd(count_at, one);
        let r = s.bvsub(end, start);
        let positive = s.bvult(start, end);
        let bounded = s.bvule(end, buffers.src.length());
        let count = tmp.read_byte(s, count_at)?.check(s, |s, byte| {
            let wide = s.zext(byte, 56);
            s.eq(wide, r)
        });
        let value = tmp.read_byte(s, value_at)?;
        let equal = value.equals(s, source);
        let in_run = s.bvult(d, r);
        let copied = s.implies(in_run, equal);
        let complete = s.and(&[positive, bounded, count, copied]);
        if let Some((r, byte)) = active {
            let equal = source.check(s, |s, v| s.eq(v, byte));
            let in_run = s.bvult(d, r);
            let scanned = s.implies(in_run, equal);
            let current = s.eq(j, k);
            Ok(s.ite(current, scanned, complete))
        } else {
            Ok(complete)
        }
    })
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Outer,
    Scan,
    Emit,
}

fn invariant(
    s: &mut Terms,
    plan: &mut ProofPlan<'_>,
    buffers: Buffers,
    block: BlockId,
    phase: Phase,
) -> Result<(), Error> {
    let mut cut = plan.cut(s, block)?;
    let state = cut.state();
    let n = buffers.src.length();
    let p = state.ghosts().map(s, "P")?;
    let k = state.ghost("k")?;
    let zero = s.bv_zero(64);
    let first = p.select(s, zero)?;
    let i = p.select(s, k)?;
    let m = s.bvadd(k, k);
    let rax = state.reg(X86Reg::RAX.id())?;
    let r = if phase == Phase::Emit {
        let byte = s.extract(rax, 7, 0);
        s.zext(byte, 56)
    } else {
        rax
    };
    let byte = s.extract(state.reg(X86Reg::RSI.id())?, 7, 0);
    let active = (phase != Phase::Outer).then_some((r, byte));
    let runs = encoding(s, state, buffers, active)?;
    let end = s.bvadd(i, r);
    let cursor = if phase == Phase::Emit { end } else { i };
    let len_reg = if buffers.out.is_some() {
        X86Reg::R11
    } else {
        X86Reg::R9
    };
    if let Some(out) = buffers.out {
        let saved = state.reg(X86Reg::R9.id())?;
        cut.assert("output pointer", s.eq(saved, out.base()))?;
    }
    let registers = [
        (X86Reg::R8, buffers.src.base(), "input pointer"),
        (X86Reg::R10, buffers.tmp.base(), "temporary pointer"),
        (X86Reg::RDI, n, "length"),
        (X86Reg::RCX, cursor, "input cursor"),
        (len_reg, m, "output cursor"),
        (X86Reg::RSP, buffers.sp, "stack pointer"),
    ];
    for (reg, expected, label) in registers {
        let actual = cut.state().reg(reg.id())?;
        cut.assert(label, s.eq(actual, expected))?;
    }
    cut.assert("P[0]", s.eq(first, zero))?
        .assert("runs use input", s.bvule(k, i))?
        .assert("prefix in bounds", s.bvule(i, n))?
        .for_all(runs)?;
    if active.is_some() {
        let max = s.bv_u64(255, 64);
        cut.assert("nonempty", s.bvult(zero, r))?
            .assert("byte count", s.bvule(r, max))?
            .assert("run in bounds", s.bvule(end, n))?;
    }
    let phase_rank = match phase {
        Phase::Outer => Unsigned::constant(s, 256),
        Phase::Scan => {
            let limit = s.bv_u64(256, 64);
            remaining(s, limit, r)?
        }
        Phase::Emit => Unsigned::constant(s, 0),
    };
    // (codec phase, bytes remaining at run start, phase within this run).
    // Finishing a run advances P[k]; beginning a scan decreases 256 to 255.
    cut.decreases([Unsigned::constant(s, 1), remaining(s, n, i)?, phase_rank]);
    Ok(())
}

fn append(s: &mut Terms, plan: &mut ProofPlan<'_>, block: BlockId) -> Result<(), Error> {
    // Both stores are complete, but m still holds 2*k. RCX has advanced.
    let mut point = plan.point(s, block)?;
    let state = point.state();
    let p = state.ghosts().map(s, "P")?;
    let k = state.ghost("k")?;
    let end = state.reg(X86Reg::RCX.id())?;
    let count = s.extract(state.reg(X86Reg::RAX.id())?, 7, 0);
    let r = s.zext(count, 56);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let next = s.bvadd(k, one);
    let hi = s.bvadd(next, one);
    let post = forall(s, "append offset", zero, hi, |s, j| {
        let at = p.select(s, j)?;
        let first = s.eq(j, zero);
        let empty = s.eq(at, zero);
        let origin = s.implies(first, empty);
        let last = s.eq(j, next);
        let start = p.select(s, k)?;
        let sum = s.bvadd(start, r);
        let step = s.eq(at, sum);
        let appended = s.implies(last, step);
        Ok(s.and2(origin, appended))
    })?;
    point
        .update(0, "k", next)?
        .split_store(s, 0, "P", next, end, post)?;
    Ok(())
}

fn codec<'a>(
    s: &mut Terms,
    body: &'a Body,
    inline: bool,
    truncate: bool,
) -> Result<(ProofPlan<'a>, Domain), Error> {
    let mut plan = ProofPlan::new(s, body)?;
    let input = plan.entry().reg(X86Reg::RDI.id())?;
    let n = plan.entry().reg(X86Reg::RSI.id())?;
    let output = plan.entry().reg(X86Reg::RDX.id())?;
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let limit = s.bv_u64(u64::MAX / 2, 64);
    let bound = s.bvule(n, limit);
    let capacity = s.bvadd(n, n);
    let src = plan.slice(s, input, n)?;
    let tmp = plan.slice(s, output, capacity)?;
    let (out, mut domain) = if inline {
        let out = plan.slice(s, plan.entry().reg(X86Reg::RCX.id())?, n)?;
        plan.reads(tmp);
        (Some(out), layout(s, &mut plan, &[src, tmp, out])?)
    } else {
        (None, layout(s, &mut plan, &[src, tmp])?)
    };
    domain.requested = s.and2(domain.requested, bound);
    domain.without_disjoint = s.and2(domain.without_disjoint, bound);
    let zero = s.bv_zero(64);
    plan.requires(s, bound)?
        .ghost_map(s, "P", 64, zero)?
        .ghost(s, "k", zero)?;
    let buffers = Buffers { src, tmp, sp, out };
    // cmp rcx,rdi; cmp rax,MAX_RUN; mov [r10 + m],al; add m,2.
    let outer = instruction(body, &[0x48, 0x39, 0xf9])?;
    let limit = if truncate { 256u32 } else { 255 };
    let mut compare = [0x48, 0x3d, 0, 0, 0, 0];
    compare[2..].copy_from_slice(&limit.to_le_bytes());
    let scan = instruction(body, &compare)?;
    let emit = instruction(body, &[0x43, 0x88, 0x04, if inline { 0x1a } else { 0x0a }])?;
    let advance = instruction(body, &[0x49, 0x83, if inline { 0xc3 } else { 0xc1 }, 0x02])?;
    invariant(s, &mut plan, buffers, outer, Phase::Outer)?;
    invariant(s, &mut plan, buffers, scan, Phase::Scan)?;
    invariant(s, &mut plan, buffers, emit, Phase::Emit)?;
    append(s, &mut plan, advance)?;
    if let Some(out) = out {
        // cmp rdi,r11 tests the next pair; cmp rax,rcx tests the run offset.
        let pairs = instruction(body, &[0x4c, 0x39, 0xdf])?;
        let (emit, regs) = if let Ok(block) = instruction(body, &[0x48, 0x39, 0xc8]) {
            (block, (X86Reg::RCX, X86Reg::RSI))
        } else {
            // GCC swaps count and value in the corrupted-value variant.
            (
                instruction(body, &[0x48, 0x39, 0xf0])?,
                (X86Reg::RSI, X86Reg::RCX),
            )
        };
        decoder::invariant(s, &mut plan, buffers, out, pairs, None)?;
        decoder::invariant(s, &mut plan, buffers, out, emit, Some(regs))?;
        let returned = plan.exit().reg(X86Reg::RAX.id())?;
        let equal = bytes_eq(
            s,
            "decoded bytes",
            plan.exit().ram(),
            out,
            src.snapshot(),
            n,
        )?;
        plan.ensures("decoded length", s.eq(returned, n))?
            .for_all(equal)?;
        return Ok((plan, domain));
    }
    let state = plan.exit();
    let k = state.ghost("k")?;
    let p = state.ghosts().map(s, "P")?;
    let first = p.select(s, zero)?;
    let last = p.select(s, k)?;
    let m = state.reg(X86Reg::RAX.id())?;
    let twice = s.bvadd(k, k);
    let runs = encoding(s, state, buffers, None)?;
    plan.ensures("P[0] = 0", s.eq(first, zero))?
        .ensures("P[k] = n", s.eq(last, n))?
        .ensures("k <= n", s.bvule(k, n))?
        .ensures("m = 2*k", s.eq(m, twice))?
        .ensures("capacity", s.bvule(m, capacity))?
        .for_all(runs)?;
    Ok((plan, domain))
}

pub(super) fn check(s: &mut Solver, image: &Image) -> Result<SealedTheorem> {
    let body = image.body("rle_encode")?;
    let (plan, domain) = codec(s, &body, false, false)?;
    seal("rle_encode", s, &plan, domain.requested)
}

pub(super) fn roundtrip(image: &Image) -> Result<SealedTheorem> {
    let body = image.body("rle_roundtrip_inline")?;
    let mut s = solver();
    let (plan, domain) = codec(&mut s, &body, true, false)?;
    let rejected = plan
        .check(&mut s, domain.without_disjoint, super::EDGES)
        .expect_err("missing separation must not pass");
    assert_eq!(rejected, CheckError::Kernel(Error::NarrowedDomain));
    println!("missing buffer disjointness: rejected (NarrowedDomain)");
    seal("rle_roundtrip_inline", &mut s, &plan, domain.requested)
}

pub(super) fn call_boundary(s: &mut Solver, image: &Image, enc: &SealedTheorem) -> Result<()> {
    let harness = image.body("rle_roundtrip")?;
    let decoder = image.body("rle_decode")?;
    let mut driver = ProofPlan::new(s, &harness)?;
    if !harness.program().same_executable_policy(decoder.program()) {
        return Err("incompatible decoder mapping".into());
    }
    let calls = &harness
        .program()
        .machine_body()
        .ok_or(Error::AbiMismatch)?
        .calls;
    let mut sites = calls.keys().copied();
    let first = sites.next().ok_or("missing encoder call")?;
    let second = sites.next().ok_or("missing decoder call")?;
    if sites.next().is_some() {
        return Err("unexpected extra call".into());
    }
    driver.call_summary(first, enc)?;
    // The encoder's exit map is not a decoder entry variable. A real second
    // summary would need a parameter for the fresh child witness and a checked
    // entry universal over that map (encoding), not an ambient hypothesis.
    let mut dec = ProofPlan::new(s, &decoder)?;
    let p = enc.summary().exit().ghost("P")?;
    if !matches!(dec.ghost(s, "P", p), Err(Error::UnboundVariable(_))) {
        return Err("unexpected cross-plan ghost binding".into());
    }
    println!(
        "separate calls bb{} -> bb{}: not proved (decoder needs a bound map and quantified entry facts)",
        first.0, second.0
    );
    Ok(())
}

fn mutation(name: &str, n: u64, clause: &str) -> Result<()> {
    let body = Image::compile(Some(name))?.body("rle_roundtrip_inline")?;
    let mut s = solver();
    let (plan, domain) = codec(&mut s, &body, true, name == "TRUNCATE_COUNT")?;
    let mut requested = domain.requested;
    for (reg, value) in [
        (X86Reg::RDI, 0x1000),
        (X86Reg::RSI, n),
        (X86Reg::RDX, 0x2000),
        (X86Reg::RCX, 0x3000),
        (X86Reg::RSP, 0x4008),
    ] {
        let fixed = s.bv_u64(value, 64);
        let eq = s.eq(plan.entry().reg(reg.id())?, fixed);
        requested = s.and2(requested, eq);
    }
    let a = s.bv_u64(0x41, 8);
    for i in 0..n {
        let addr = s.bv_u64(0x1000 + i, 64);
        let byte = s.select(plan.entry().ram(), addr);
        let eq = s.eq(byte, a);
        requested = s.and2(requested, eq);
    }
    replay(
        &format!("{name} ({n} x 0x41)"),
        &mut s,
        &plan,
        requested,
        clause,
    )
}

pub(super) fn negatives() -> Result<()> {
    mutation("TRUNCATE_COUNT", 256, "decoded length")?;
    mutation("WRONG_LENGTH", 1, "decoded length")?;
    mutation("CORRUPT_VALUE", 1, "decoded bytes")
}
