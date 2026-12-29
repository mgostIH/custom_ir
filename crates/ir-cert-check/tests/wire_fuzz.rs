//! Deterministic hostile wire-parser fuzzing for `ir-cert-check` (§4c.13).
//!
//! Feeds truncated, bit-flipped, tag-mutated, varint-inflated, and pseudo-random
//! byte buffers into `wire::decode` and `verify` to guarantee zero panics and
//! strict rejection of malformed certificates.
use std::num::NonZeroU16;

use ir_cert_check::array::ArrayRule;
use ir_cert_check::{
    Certificate, CheckerBudget, CheckerLimits, ContextId, ContextNode, DeclId, Declaration,
    ExpectedProblem, Expr, ExprId, Judgment, Op, Ownership, ProofNode, Rule, Sort,
    verify, wire,
};

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next() as usize) % upper
        }
    }
}

fn seed_cert() -> Certificate {
    let a = Sort::Array {
        index: NonZeroU16::new(8).expect("nz"),
        value: NonZeroU16::new(8).expect("nz"),
    };
    let b8 = Sort::Bv(NonZeroU16::new(8).expect("nz"));
    Certificate {
        declarations: vec![
            Declaration { name: "A".into(), sort: a, ownership: Ownership::ImmutableFormal },
            Declaration { name: "i".into(), sort: b8, ownership: Ownership::ImmutableFormal },
            Declaration { name: "v".into(), sort: b8, ownership: Ownership::ImmutableFormal },
            Declaration { name: "r".into(), sort: b8, ownership: Ownership::Auxiliary },
        ],
        expressions: vec![
            Expr { sort: a, op: Op::Var(DeclId(0)), args: vec![] },
            Expr { sort: b8, op: Op::Var(DeclId(1)), args: vec![] },
            Expr { sort: b8, op: Op::Var(DeclId(2)), args: vec![] },
            Expr { sort: b8, op: Op::Var(DeclId(3)), args: vec![] },
            Expr { sort: a, op: Op::Store, args: vec![ExprId(0), ExprId(1), ExprId(2)] },
            Expr { sort: b8, op: Op::Select, args: vec![ExprId(4), ExprId(1)] },
            Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(5), ExprId(2)] },
            Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(3), ExprId(2)] },
            Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(1), ExprId(1)] }, // 8: i == i
            Expr { sort: b8, op: Op::Select, args: vec![ExprId(0), ExprId(1)] },     // 9: select(A, i)
            Expr { sort: b8, op: Op::Ite, args: vec![ExprId(8), ExprId(2), ExprId(9)] }, // 10: ite(i==i, v, A[i])
        ],
        contexts: vec![ContextNode::Root],
        proofs: vec![
            ProofNode {
                conclusion: Judgment::TermEq { ctx: ContextId(0), lhs: ExprId(5), rhs: ExprId(10) },
                rule: Rule::Array(ArrayRule::ReadOverWriteUncond),
            },
            ProofNode {
                conclusion: Judgment::SatPreserving { from: ExprId(6), to: ExprId(7) },
                rule: Rule::Array(ArrayRule::OneSidedAbstraction {
                    replacements: vec![(ExprId(5), DeclId(3))],
                    retained: vec![],
                }),
            },
        ],
    }
}

#[test]
fn hostile_wire_fuzz_never_panics_or_blows_budget() {
    let cert = seed_cert();
    let encoded = wire::encode(&cert).expect("encode seed");
    let expected = ExpectedProblem {
        declarations: &cert.declarations,
        expressions: &cert.expressions,
        contexts: &cert.contexts,
        conclusion: &cert.proofs.last().expect("root").conclusion,
    };
    let limits = CheckerLimits {
        max_certificate_bytes: 4096,
        max_declarations: 64,
        max_expressions: 128,
        max_contexts: 32,
        max_proofs: 64,
        max_work: 100_000,
        max_allocated_bytes: 1 << 20,
        ..CheckerLimits::default()
    };

    verify(&expected, &encoded, limits).expect("seed verifies");

    // Every strict prefix and trailing byte must fail cleanly.
    for len in 0..encoded.len() {
        assert!(wire::decode(&encoded[..len], &mut CheckerBudget::new(limits)).is_err());
    }
    let mut trailing = encoded.clone();
    trailing.push(0);
    assert!(wire::decode(&trailing, &mut CheckerBudget::new(limits)).is_err());

    // 2,000 deterministic mutations over the encoded frame + 500 pure random headers.
    let mut rng = SplitMix64(0xC0DE_98C0_2026_1229);
    for _ in 0..2_000 {
        let mut buf = encoded.clone();
        let edits = 1 + rng.range(4);
        for _ in 0..edits {
            match rng.range(4) {
                0 if !buf.is_empty() => {
                    let i = rng.range(buf.len());
                    buf[i] ^= 1u8 << rng.range(8);
                }
                1 if !buf.is_empty() => {
                    let i = rng.range(buf.len());
                    buf[i] = (rng.next() & 0xff) as u8;
                }
                2 if !buf.is_empty() => {
                    let i = rng.range(buf.len());
                    buf.insert(i, 0xff);
                }
                _ if buf.len() > 1 => {
                    let i = rng.range(buf.len());
                    buf.remove(i);
                }
                _ => {}
            }
        }
        if buf == encoded {
            continue;
        }
        let mut budget = CheckerBudget::new(limits);
        if let Ok(decoded) = wire::decode(&buf, &mut budget) {
            let reencoded = wire::encode(&decoded).expect("reencode");
            let redecoded = wire::decode(&reencoded, &mut CheckerBudget::new(limits))
                .expect("redecode canonical round-trip");
            assert_eq!(redecoded, decoded);
            let _ = verify(&expected, &reencoded, limits);
        }
        let _ = verify(&expected, &buf, limits);
    }

    // Random bytes carrying the valid header magic/version/profile.
    for _ in 0..500 {
        let len = rng.range(96);
        let mut buf = Vec::with_capacity(16 + len);
        buf.extend_from_slice(b"CIRTCERT");
        buf.extend_from_slice(&wire::VERSION.to_le_bytes());
        buf.extend_from_slice(&wire::CORE_PROFILE.to_le_bytes());
        buf.extend_from_slice(&[0; 4]);
        for _ in 0..len {
            buf.push((rng.next() & 0xff) as u8);
        }
        let mut budget = CheckerBudget::new(limits);
        let _ = wire::decode(&buf, &mut budget);
    }
}
