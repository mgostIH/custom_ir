//! The requested decoder domain and concrete seed predicates, authored over
//! qualified entry declarations. The kernel checks layout coverage separately.
use super::{
    BvVal, Error, ExprId, InhabitationSeed, LiveExpr, RawExprArena, RawOp, RawSort, Register,
    Result, State, Terms, X86Reg, array,
};
use RawOp::{Add, And, Eq, Extract, Ite, Or, Select, Sext, Sub, Ule};

fn word(r: &mut RawExprArena, value: u64) -> ExprId {
    r.bv(BvVal::from_u64(value, 64))
}

fn valid(r: &mut RawExprArena, addr: ExprId, len: ExprId) -> Result<ExprId, Error> {
    let zero = word(r, 0);
    let one = word(r, 1);
    let empty = r.apply(Eq, &[len, zero])?;
    let last = r.apply(Sub, &[len, one])?;
    let delta = r.apply(Ite, &[empty, zero, last])?;
    let end = r.apply(Add, &[addr, delta])?;
    let nowrap = r.apply(Ule, &[addr, end])?;
    let low = r.apply(Extract { hi: 47, lo: 0 }, &[addr])?;
    let canonical = r.apply(Sext(16), &[low])?;
    let valid = r.apply(Eq, &[addr, canonical])?;
    let high = Extract { hi: 63, lo: 47 };
    let first = r.apply(high, &[addr])?;
    let last = r.apply(high, &[end])?;
    let same_half = r.apply(Eq, &[first, last])?;
    let range = r.apply(And, &[nowrap, same_half])?;
    r.apply(And, &[valid, range])
}

fn separate(
    r: &mut RawExprArena,
    (a, n): (ExprId, ExprId),
    (b, m): (ExprId, ExprId),
) -> Result<ExprId, Error> {
    let zero = word(r, 0);
    let x = r.apply(Eq, &[n, zero])?;
    let y = r.apply(Eq, &[m, zero])?;
    let empty = r.apply(Or, &[x, y])?;
    let ab = r.apply(Sub, &[b, a])?;
    let ba = r.apply(Sub, &[a, b])?;
    let left = r.apply(Ule, &[n, ab])?;
    let right = r.apply(Ule, &[m, ba])?;
    let apart = r.apply(And, &[left, right])?;
    r.apply(Or, &[empty, apart])
}

pub(super) fn predicates(
    s: &mut Terms,
    entry: &State,
) -> Result<
    (
        LiveExpr,
        InhabitationSeed,
        InhabitationSeed,
        InhabitationSeed,
    ),
    Error,
> {
    let mut r = RawExprArena::new();
    let w = RawSort::bv(64)?;
    let args = [
        (r.declare("P", array(64)?), entry.live_ghost(s, "P")?),
        (r.declare("k", w), entry.live_ghost(s, "k")?),
        (r.declare("n", w), entry.live_ghost(s, "n")?),
        (
            r.declare("snapshot", array(8)?),
            entry.live_ghost(s, "src_snapshot")?,
        ),
        (r.declare("source", w), entry.live_ghost(s, "src_base")?),
        (r.declare("tmp", w), entry.live_reg(s, X86Reg::RDI.id())?),
        (r.declare("m", w), entry.live_reg(s, X86Reg::RSI.id())?),
        (r.declare("out", w), entry.live_reg(s, X86Reg::RDX.id())?),
        (r.declare("sp", w), entry.live_reg(s, X86Reg::RSP.id())?),
        (r.declare("ram", array(8)?), entry.live_ram(s)?),
    ];
    let [p, k, n, snapshot, source, tmp, m, out, sp, ram] = args.map(|(decl, _)| decl.expr());
    let zero = word(&mut r, 0);
    let eight = word(&mut r, 8);
    let nine = word(&mut r, 9);
    let limit = word(&mut r, u64::MAX / 2);
    let first = r.apply(Select, &[p, zero])?;
    let last = r.apply(Select, &[p, k])?;
    let twice = r.apply(Add, &[k, k])?;
    let mut token = r.apply(Select, &[ram, sp])?;
    for i in 1..8 {
        let offset = word(&mut r, i);
        let addr = r.apply(Add, &[sp, offset])?;
        let byte = r.apply(Select, &[ram, addr])?;
        token = r.apply(RawOp::Concat, &[byte, token])?;
    }
    let low = r.apply(Extract { hi: 47, lo: 0 }, &[token])?;
    let canonical = r.apply(Sext(16), &[low])?;
    let residue = r.apply(Extract { hi: 3, lo: 0 }, &[sp])?;
    let alignment = r.bv(BvVal::from_u64(8, 4));
    let mut scalar = r.apply(Ule, &[n, limit])?;
    for clause in [
        r.apply(Ule, &[k, n])?,
        r.apply(Eq, &[m, twice])?,
        r.apply(Eq, &[first, zero])?,
        r.apply(Eq, &[last, n])?,
        r.apply(Eq, &[residue, alignment])?,
        r.apply(Eq, &[token, canonical])?,
        valid(&mut r, sp, nine)?,
        valid(&mut r, source, n)?,
        valid(&mut r, tmp, m)?,
        valid(&mut r, out, n)?,
        separate(&mut r, (tmp, m), (out, n))?,
        separate(&mut r, (tmp, m), (sp, eight))?,
        separate(&mut r, (out, n), (sp, eight))?,
    ] {
        scalar = r.apply(And, &[scalar, clause])?;
    }
    let requested = LiveExpr::from_raw(s, &r, scalar, &args)?;
    // Fix a complete machine layout, the selected map entries and the bytes
    // used by the 72-bit predicate. No quantified premise enters the seed.
    let mut seed = |len: u64, count: u64| -> Result<InhabitationSeed, Error> {
        let mut pred = r.boolean(true);
        for (expr, value) in [
            (source, 0x1000),
            (tmp, 0x2000),
            (out, 0x3000),
            (sp, 0x4008),
            (token, 0x1234),
            (first, 0),
            (last, len),
            (n, len),
            (k, len),
            (m, len * 2),
        ] {
            let fixed = word(&mut r, value);
            let eq = r.apply(Eq, &[expr, fixed])?;
            pred = r.apply(And, &[pred, eq])?;
        }
        if len != 0 {
            for (mem, addr, byte) in [
                (snapshot, 0x1000, 0x41),
                (ram, 0x2000, count),
                (ram, 0x2001, 0x41),
            ] {
                let addr = word(&mut r, addr);
                let actual = r.apply(Select, &[mem, addr])?;
                let expected = r.bv(BvVal::from_u64(byte, 8));
                let eq = r.apply(Eq, &[actual, expected])?;
                pred = r.apply(And, &[pred, eq])?;
            }
        }
        let proposition = LiveExpr::from_raw(s, &r, pred, &args)?;
        InhabitationSeed::new(s, proposition)
    };
    Ok((requested, seed(0, 0)?, seed(1, 1)?, seed(1, 0)?))
}
