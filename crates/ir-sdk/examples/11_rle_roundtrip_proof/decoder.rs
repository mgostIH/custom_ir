use super::{Buffers, Result, encoding, remaining};
use ir_sdk::verify::script::*;

// The encoder and decoder in the inlined driver share k and P. At each
// decoder cut RDI is the byte position in tmp and RDX the output cursor.
pub(super) fn invariant(
    s: &mut Terms,
    plan: &mut ProofPlan<'_>,
    buffers: Buffers,
    out: Slice,
    block: BlockId,
    run: Option<(X86Reg, X86Reg)>,
) -> Result<(), Error> {
    let inner = run.is_some();
    let mut cut = plan.cut(s, block)?;
    let state = cut.state();
    let n = buffers.src.length();
    let k = state.ghost("k")?;
    let p = state.ghosts().map(s, "P")?;
    let zero = s.bv_zero(64);
    let first = p.select(s, zero)?;
    let last = p.select(s, k)?;
    let m = s.bvadd(k, k);
    let t = state.reg(X86Reg::RDI.id())?;
    let half = s.extract(t, 63, 1);
    let l = s.zext(half, 1);
    let twice = s.bvadd(l, l);
    let start = p.select(s, l)?;
    let y = state.reg(X86Reg::RDX.id())?;
    let j = if inner {
        state.reg(X86Reg::RAX.id())?
    } else {
        zero
    };
    let position = s.bvadd(start, j);
    let runs = encoding(s, state, buffers, None)?;
    let prefix = bytes_eq(
        s,
        "decoded prefix",
        state.ram(),
        out,
        buffers.src.snapshot(),
        y,
    )?;
    let registers = [
        (X86Reg::RSP, buffers.sp, "stack pointer"),
        (X86Reg::R9, out.base(), "output pointer"),
        (X86Reg::R10, buffers.tmp.base(), "temporary pointer"),
        (X86Reg::R11, m, "encoded length"),
    ];
    for (reg, expected, label) in registers {
        let actual = cut.state().reg(reg.id())?;
        cut.assert(label, s.eq(actual, expected))?;
    }
    let before_end = if inner { s.bvult(l, k) } else { s.bvule(l, k) };
    let low = s.extract(j, 7, 0);
    let cursor = s.concat(l, low);
    cut.assert("P[0] = 0", s.eq(first, zero))?
        .assert("P[k] = n", s.eq(last, n))?
        .assert("k <= n", s.bvule(k, n))?
        .assert("pair boundary", s.eq(t, twice))?
        .assert("pair in bounds", before_end)?
        .assert("output cursor", s.eq(y, position))?
        .assert("prefix in bounds", s.bvule(y, n))?
        .for_all(runs)?
        .for_all(prefix)?
        // Request the run's count at d=0 and the next output byte at d=j.
        .cursor(cursor);
    let phase = if let Some((count_reg, value_reg)) = run {
        let one = s.bv_u64(1, 64);
        let next = s.bvadd(l, one);
        let end = p.select(s, next)?;
        let r = s.bvsub(end, start);
        let count = cut.state().reg(count_reg.id())?;
        let value = s.extract(cut.state().reg(value_reg.id())?, 7, 0);
        let index = s.bvadd(t, one);
        let tmp = buffers.tmp.at(s, cut.state().ram())?;
        let loaded = tmp
            .read_byte(s, index)?
            .check(s, |s, byte| s.eq(byte, value));
        let max = s.bv_u64(255, 64);
        cut.assert("next run", s.bvult(start, end))?
            .assert("run in bounds", s.bvule(end, n))?
            .assert("count", s.eq(count, r))?
            .assert("count fits byte", s.bvule(r, max))?
            .assert("loaded byte", loaded)?
            .assert("within run", s.bvule(j, r))?;
        remaining(s, max, j)?
    } else {
        Unsigned::constant(s, 256)
    };
    cut.decreases([Unsigned::constant(s, 0), remaining(s, k, l)?, phase]);
    Ok(())
}
