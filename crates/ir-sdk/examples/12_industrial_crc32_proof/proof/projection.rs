//! Pure terms shared between the open equations and the factored ELF checks.
//! Lane zero and byte zero occupy the low bits throughout.
use super::{Result, algebra, scripts};
use ir_sdk::verify::script::*;

pub(super) type Lanes = [Term; 4];

pub(super) fn pack(s: &mut Terms, [a, b, c, d]: Lanes) -> Term {
    let ab = s.concat(b, a);
    let abc = s.concat(c, ab);
    s.concat(d, abc)
}

pub(super) fn concat(raw: &mut RawExprArena, words: &[ExprId]) -> Result<ExprId, Error> {
    let (&lo, rest) = words.split_first().ok_or(Error::InvalidTerm)?;
    rest.iter()
        .try_fold(lo, |acc, &hi| raw.apply(RawOp::Concat, &[hi, acc]))
}

pub(super) fn extract(
    raw: &mut RawExprArena,
    x: ExprId,
    lo: u16,
    width: u16,
) -> Result<ExprId, Error> {
    raw.apply(
        RawOp::Extract {
            hi: lo + width - 1,
            lo,
        },
        &[x],
    )
}

pub(super) fn unpack(raw: &mut RawExprArena, x: ExprId) -> Result<[ExprId; 4], Error> {
    Ok([
        extract(raw, x, 0, 128)?,
        extract(raw, x, 128, 128)?,
        extract(raw, x, 256, 128)?,
        extract(raw, x, 384, 128)?,
    ])
}

// The same explicit columns as LinearMap::apply_raw, with a sign-bit mask
// instead of Boolean equality. This form survives stream lowering unchanged.
pub(super) fn project(raw: &mut RawExprArena, m: &AffineMap, x: ExprId) -> Result<ExprId, Error> {
    let mut sum = raw.bv(m.constant().clone());
    for (i, column) in m.linear().columns().iter().enumerate() {
        let bit = extract(raw, x, i as u16, 1)?;
        let mask = raw.apply(RawOp::Sext(31), &[bit])?;
        let column = raw.bv(column.clone());
        let part = raw.apply(RawOp::BvAnd, &[mask, column])?;
        sum = raw.apply(RawOp::BvXor, &[sum, part])?;
    }
    Ok(sum)
}

// Construct the factored expressions directly on the destination inputs.
// Substituting after lowering would distribute slices through nested XORs a
// second time, turning the ~94k-node Barrett goal into a multi-million-node DAG.
trait Polynomial {
    type Word: Copy;
    fn bits(&mut self, x: Self::Word, lo: u16, width: u16) -> Result<Self::Word, Error>;
    fn xor(&mut self, x: Self::Word, y: Self::Word) -> Result<Self::Word, Error>;
    fn shr(&mut self, x: Self::Word, n: u64) -> Result<Self::Word, Error>;
    fn shl128(&mut self, x: Self::Word, n: u32) -> Result<Self::Word, Error>;

    // Multiplication by a fixed nonzero scalar: XOR of its set-bit shifts.
    fn times(&mut self, x: Self::Word, mut k: u64) -> Result<Self::Word, Error> {
        let mut result = self.shl128(x, k.trailing_zeros())?;
        k &= k - 1;
        while k != 0 {
            let product = self.shl128(x, k.trailing_zeros())?;
            result = self.xor(result, product)?;
            k &= k - 1;
        }
        Ok(result)
    }

    fn pair(&mut self, x: Self::Word, lo: u64, hi: u64) -> Result<Self::Word, Error> {
        let a = self.bits(x, 0, 64)?;
        let b = self.bits(x, 64, 64)?;
        let a = self.times(a, lo)?;
        let b = self.times(b, hi)?;
        self.xor(a, b)
    }

    fn collapse(&mut self, [mut x, b, c, d]: [Self::Word; 4]) -> Result<Self::Word, Error> {
        const K4: u64 = 0x1_4cd0_0bd6;
        for next in [b, c, d] {
            let folded = self.pair(x, 0xf20c_0dfe, K4)?;
            x = self.xor(folded, next)?;
        }
        let hi = self.shr(x, 64)?;
        let lo = self.bits(x, 0, 64)?;
        let product = self.times(lo, K4)?;
        let y = self.xor(product, hi)?;
        let hi = self.shr(y, 32)?;
        let lo = self.bits(y, 0, 32)?;
        let product = self.times(lo, 0xdd45_aab8)?;
        let r = self.xor(hi, product)?;
        let r64 = self.bits(r, 0, 64)?;
        let quotient = self.times(r64, 0xdea7_13f1)?;
        let q = self.bits(quotient, 0, 32)?;
        let correction = self.times(q, 0x1_05ec_76f1)?;
        let reduced = self.xor(r, correction)?;
        self.bits(reduced, 32, 32)
    }
}

impl Polynomial for RawExprArena {
    type Word = ExprId;
    fn bits(&mut self, x: ExprId, lo: u16, width: u16) -> Result<ExprId, Error> {
        extract(self, x, lo, width)
    }
    fn xor(&mut self, x: ExprId, y: ExprId) -> Result<ExprId, Error> {
        self.apply(RawOp::BvXor, &[x, y])
    }
    fn shr(&mut self, x: ExprId, n: u64) -> Result<ExprId, Error> {
        let shift = self.bv(BvVal::from_u64(n, 128));
        self.apply(RawOp::LShr, &[x, shift])
    }
    fn shl128(&mut self, x: ExprId, n: u32) -> Result<ExprId, Error> {
        let RawSort::Bv(width) = self.sort(x)? else {
            return Err(Error::InvalidTerm);
        };
        let wide = self.apply(RawOp::Zext(128 - width.get()), &[x])?;
        let shift = self.bv(BvVal::from_u64(u64::from(n), 128));
        self.apply(RawOp::Shl, &[wide, shift])
    }
}

impl Polynomial for Terms {
    type Word = Term;
    fn bits(&mut self, x: Term, lo: u16, width: u16) -> Result<Term, Error> {
        Ok(self.extract(x, u32::from(lo + width - 1), lo.into()))
    }
    fn xor(&mut self, x: Term, y: Term) -> Result<Term, Error> {
        Ok(self.bvxor(x, y))
    }
    fn shr(&mut self, x: Term, n: u64) -> Result<Term, Error> {
        let shift = self.bv_u64(n, 128);
        Ok(self.bvlshr(x, shift))
    }
    fn shl128(&mut self, x: Term, n: u32) -> Result<Term, Error> {
        let wide = self.zext(x, 128 - self.width(x));
        let shift = self.bv_u64(u64::from(n), 128);
        Ok(self.bvshl(wide, shift))
    }
}

pub(super) fn lane(raw: &mut RawExprArena, x: ExprId) -> Result<ExprId, Error> {
    raw.pair(x, 0x740e_ef02, 0x9e4a_ddf8)
}

pub(super) fn barrett(raw: &mut RawExprArena, z: ExprId) -> Result<ExprId, Error> {
    let lanes = unpack(raw, z)?;
    raw.collapse(lanes)
}

pub(super) fn step(s: &mut Terms, mut z: Lanes, data: Lanes) -> Result<Lanes, Error> {
    for (x, input) in z.iter_mut().zip(data) {
        let folded = s.pair(*x, 0x740e_ef02, 0x9e4a_ddf8)?;
        *x = s.bvxor(folded, input);
    }
    Ok(z)
}

pub(super) fn compact(s: &mut Terms, lanes: Lanes) -> Result<Term, Error> {
    s.collapse(lanes)
}

fn projection_body() -> Result<Body, Error> {
    Body::parse(
        MachineKind::X86SysVElf64,
        Address {
            context: ContextId(0),
            pc: 0x1000,
        },
        "fn @projection(%0:bv512, %1:bv512, %2:bv32, %3:bv8) -> bv512 { entry: ret %0 }",
    )
}

// One unconditional return edge, with no intermediate equalities or hypotheses.
fn barrett_plan<'a>(s: &mut Solver, body: &'a Body, m: AffineMap) -> Result<(ProofPlan<'a>, Term)> {
    let mut plan = ProofPlan::new(s, body)?;
    // The body returns %0 unchanged. Name that unconstrained input directly
    // so binding the return slot doesn't rebuild and expand the entire XOR DAG.
    let x = plan.entry().value(ValueId(0))?;
    let z = std::array::from_fn(|i| {
        let lo = i as u32 * 128;
        s.extract(x, lo + 127, lo)
    });
    let lhs = compact(s, z)?;
    let rhs = m.apply(s, x)?;
    let equation = s.eq(lhs, rhs);
    plan.ensures("Barrett = M", equation)?;
    Ok((plan, equation))
}

pub(crate) fn prove_barrett() -> Result<()> {
    let body = projection_body()?;
    let mut s = scripts::solver();
    let (plan, equation) = barrett_plan(&mut s, &body, algebra::manual()?)?;
    let nodes = s.topological(&[equation]).len();
    let all = s.tt();
    let before = s.stats();
    let start = std::time::Instant::now();
    let checked = plan.check(&mut s, all, 1);
    let elapsed = start.elapsed();
    let delta = s.stats().delta_since(&before);
    println!(
        "Barrett(z:bv512) = M(z): {nodes} equation DAG nodes, {elapsed:?}, {}",
        super::work(&delta)
    );
    checked?
        .summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    assert_eq!(delta.fresh_gates, 0);
    assert_eq!(delta.cdcl_ticks, 0);
    assert!(delta.gf2_packed_proofs > 0);
    assert!(delta.gf2_packed_work > 0);
    Ok(())
}

pub(crate) fn reject_bad_column() -> Result<()> {
    let body = projection_body()?;
    let mut s = scripts::solver();
    let mut columns = algebra::manual_columns();
    columns[0] = BvVal::from_u64(columns[0].low_u64() ^ 1, 32);
    let mutant = AffineMap::new(LinearMap::new(columns)?, BvVal::zero(32))?;
    let (plan, _) = barrett_plan(&mut s, &body, mutant)?;
    let all = s.tt();
    let error = plan
        .check_with_replay(&mut s, all, 1, 1)
        .expect_err("bit 0 of column 0 was flipped");
    let CheckError::Kernel(Error::Diagnostic(d)) = error else {
        return Err(error.into());
    };
    assert_eq!(d.clause, "Barrett = M", "{d}");
    assert!(!d.values.is_empty());
    assert_eq!(
        d.classification,
        Classification::EntryReplayedCounterexample,
        "{d}"
    );
    println!("M[0] bit 0 flipped: rejected ({d})");
    Ok(())
}
