//! The ELF proof checks all four lane transitions and their factored
//! polynomial reduction. Equating that reduction to the dense projection M
//! is an independent, open equation; see the opt-in reproducer below.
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

// cargo test --release -p ir-sdk --test proof_industrial_crc32 reproduce_barrett -- --ignored --nocapture
//
// Original one-edge, tt-domain VC. No RAM, guards, calls or induction. The
// three extra formals from the projection harness are unused. Left: four
// 128-bit lanes, three 0x00/0x11 folds, two narrowing folds and reflected
// Barrett (constant PCLMULs expanded to XORs of shifts). Right: 512 XORed
// ITE(extract(z,i)==1, M[i], 0) terms. The SDK exposes the tick limit and
// returned reason, but no gate/CDCL/linear-work or fallback counters.
//
// Observed: 93,311 equation DAG nodes and Solver(TickLimit) at 8B ticks.
// Suspected sat-smt causes (not directly reported via public SDK counters):
// distributing extract over BvXor (term.rs:2088-2099,2372-2379); gf2.rs caps
// MAX_NODES=32768 distinct (Term, bit) entries, MAX_ATOMS_PER_BIT=256 and
// MAX_TOTAL_ATOMS=1048576 (gf2.rs:25,31,33; gf2.rs:1244-1290 descends into
// Not(Eq)); gf2_linear.rs:847-858 skips Not(Eq) during packed extraction.
// A timeout remains an error; this test turns green only with a real proof.
#[test]
#[ignore = "open symbolic Barrett = M equation; 8 billion solver ticks"]
fn reproduce_barrett() -> Result<()> {
    let body = Body::parse(
        MachineKind::X86SysVElf64,
        Address {
            context: ContextId(0),
            pc: 0x1000,
        },
        "fn @projection(%0:bv512, %1:bv512, %2:bv32, %3:bv8) -> bv512 { entry: ret %0 }",
    )?;
    let mut s = scripts::solver();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let x = plan.exit().returns()[0];
    let z = std::array::from_fn(|i| {
        let lo = i as u32 * 128;
        s.extract(x, lo + 127, lo)
    });
    let lhs = compact(&mut s, z);
    let rhs = algebra::manual()?.apply(&mut s, x)?;
    let equation = s.eq(lhs, rhs);
    plan.ensures("Barrett = M", equation)?;
    let all = s.tt();
    eprintln!(
        "Barrett(z:bv512) = M(z): {} equation DAG nodes, {} ticks/query",
        s.topological(&[equation]).len(),
        scripts::TICKS
    );
    let start = std::time::Instant::now();
    let checked = plan.check(&mut s, all, 1);
    eprintln!(
        "elapsed {:.2?}; solver gate and fallback counters unavailable in script::Solver",
        start.elapsed()
    );
    checked?
        .summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    Ok(())
}
