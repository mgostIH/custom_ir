//! The ELF proof checks all four lane transitions and their factored
//! polynomial reduction. Its equality to the dense projection M is checked
//! separately on all 512-bit inputs, not assumed in the ELF proof.
use super::{Result, algebra, scripts};
use ir_sdk::verify::script::*;

pub(super) type Lanes = [Term; 4];

pub(super) fn pack(s: &mut Terms, [a, b, c, d]: Lanes) -> Term {
    let ab = s.concat(b, a);
    let abc = s.concat(c, ab);
    s.concat(d, abc)
}

// Polynomial multiplication by a fixed scalar: XOR of the set-bit shifts.
fn times(s: &mut Terms, x: Term, mut k: u64) -> Term {
    let x = s.zext(x, 128 - s.width(x));
    let mut result = s.bv_zero(128);
    while k != 0 {
        let shift = s.bv_u64(u64::from(k.trailing_zeros()), 128);
        let product = s.bvshl(x, shift);
        result = s.bvxor(result, product);
        k &= k - 1;
    }
    result
}

fn pair(s: &mut Terms, x: Term, lo: u64, hi: u64) -> Term {
    let a = s.extract(x, 63, 0);
    let b = s.extract(x, 127, 64);
    let a = times(s, a, lo);
    let b = times(s, b, hi);
    s.bvxor(a, b)
}

pub(super) fn step(s: &mut Terms, z: Lanes, data: Lanes) -> Lanes {
    std::array::from_fn(|i| {
        let lane = pair(s, z[i], 0x740e_ef02, 0x9e4a_ddf8);
        s.bvxor(lane, data[i])
    })
}

pub(super) fn compact(s: &mut Terms, [mut x, b, c, d]: Lanes) -> Term {
    const K4: u64 = 0x1_4cd0_0bd6;
    for next in [b, c, d] {
        let folded = pair(s, x, 0xf20c_0dfe, K4);
        x = s.bvxor(folded, next);
    }
    let n64 = s.bv_u64(64, 128);
    let n32 = s.bv_u64(32, 128);
    let hi = s.bvlshr(x, n64);
    let lo = s.extract(x, 63, 0);
    let product = times(s, lo, K4);
    let y = s.bvxor(product, hi);
    let hi = s.bvlshr(y, n32);
    let lo = s.extract(y, 31, 0);
    let product = times(s, lo, 0xdd45_aab8);
    let r = s.bvxor(hi, product);
    let r64 = s.extract(r, 63, 0);
    let quotient = times(s, r64, 0xdea7_13f1);
    let q = s.extract(quotient, 31, 0);
    let correction = times(s, q, 0x1_05ec_76f1);
    let reduced = s.bvxor(r, correction);
    s.extract(reduced, 63, 32)
}

// IR-only equation for the base byte transfer used in the matrix powers.
pub(super) fn prove_byte() -> Result<()> {
    let body = Body::parse(
        MachineKind::X86SysVElf64,
        Address {
            context: ContextId(0),
            pc: 0x1000,
        },
        "fn @byte(%0:bv32, %1:bv8) -> bv32 { entry: ret %0 }",
    )?;
    let mut s = scripts::solver();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let a = plan.exit().returns()[0];
    let b = plan.entry().value(ValueId(1))?;
    let data = s.zext(b, 24);
    let seeded = s.bvxor(a, data);
    let lhs = algebra::byte(&mut s, a, b);
    let rhs = algebra::transition(1)?.apply(&mut s, seeded)?;
    plan.ensures("byte transfer", s.eq(lhs, rhs))?;
    let all = s.tt();
    let theorem = plan.check(&mut s, all, 1)?;
    theorem
        .summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    Ok(())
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
    let lhs = compact(s, z);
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
    println!("Barrett(z:bv512) = M(z): {nodes} equation DAG nodes, {elapsed:?}, {delta:?}");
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
