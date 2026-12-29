use std::num::NonZeroU16;

use ir_cert_check::{
    Certificate, CheckedBitVector, CheckerBudget, CheckerLimits, ContextId, ContextNode, ErrorKind,
    ExpectedProblem, Expr, ExprId, Judgment, Op, ProofNode, Rule, Section, Sort, verify, wire,
};

// Independently written golden encoding: the 9-bit number 0x134 equals itself.
const GOLDEN: &[u8] = &[
    b'C', b'I', b'R', b'T', b'C', b'E', b'R', b'T', 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 8, 0, 0,
    0, 1, 0, 1, 9, 2, 0x34, 0x01, 0, 3, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2,
];

fn fixture() -> Certificate {
    let width = NonZeroU16::new(9).expect("nonzero");
    let value = CheckedBitVector::new(width, vec![0x34, 0x01]).expect("9-bit constant");
    Certificate {
        declarations: vec![],
        expressions: vec![Expr {
            sort: Sort::Bv(width),
            op: Op::Bits(value),
            args: vec![],
        }],
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode {
            conclusion: Judgment::TermEq {
                ctx: ContextId(0),
                lhs: ExprId(0),
                rhs: ExprId(0),
            },
            rule: Rule::Refl,
        }],
    }
}

fn expected(c: &Certificate) -> ExpectedProblem<'_> {
    ExpectedProblem {
        declarations: &[],
        expressions: &c.expressions,
        contexts: &c.contexts,
        conclusion: &c.proofs[0].conclusion,
    }
}

fn malformed(bytes: &[u8]) {
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let e = wire::decode(bytes, &mut budget).expect_err("noncanonical or truncated certificate");
    assert_eq!(e.kind, ErrorKind::Malformed, "{e}");
    assert!(
        e.location
            .byte_offset
            .is_some_and(|offset| offset <= bytes.len())
    );
}

#[test]
fn independent_little_endian_golden_matches_both_directions() {
    let c = fixture();
    assert_eq!(wire::encode(&c).expect("encode"), GOLDEN);
    let problem = expected(&c);
    let summary = verify(&problem, GOLDEN, CheckerLimits::default()).expect("golden");
    assert_eq!(summary.conclusion(), &c.proofs[0].conclusion);
    let mut changed = GOLDEN.to_vec();
    changed[30] ^= 1;
    assert_eq!(
        verify(&problem, &changed, CheckerLimits::default())
            .expect_err("different numeral")
            .kind,
        ErrorKind::ExpectedMismatch
    );
}

#[test]
fn every_truncation_and_trailing_bytes_are_rejected() {
    for i in 0..GOLDEN.len() {
        malformed(&GOLDEN[..i]);
    }
    let mut extra = GOLDEN.to_vec();
    extra.push(0);
    malformed(&extra);
    extra[40] += 1;
    malformed(&extra);
}

#[test]
fn header_profile_reserved_bits_tags_and_duplicate_ids_are_strict() {
    for i in [0, 8, 10, 12, 15, 27, 29, 39, 46, 50] {
        let mut bytes = GOLDEN.to_vec();
        bytes[i] = 0xff;
        malformed(&bytes);
    }
    let mut duplicate = GOLDEN.to_vec();
    duplicate.splice(16..21, [9, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]);
    let err = wire::decode(
        &duplicate,
        &mut CheckerBudget::new(CheckerLimits::default()),
    )
    .expect_err("duplicate declaration");
    assert_eq!(err.kind, ErrorKind::Malformed);
    assert_eq!(err.location.section, Section::Declarations);
    assert_eq!(err.location.node, Some(1));
    assert_eq!(err.location.byte_offset, Some(25));
}

#[test]
fn nonminimal_overflowing_varints_and_noncanonical_padding() {
    for fields in [
        &[0x89, 0][..],
        &[0x80, 0x80, 0x80, 0x80, 0x10],
        &[0xff, 0xff, 0x04],
        &[0],
    ] {
        let mut bytes = GOLDEN.to_vec();
        bytes.splice(28..29, fields.iter().copied());
        bytes[21] = 7 + fields.len() as u8;
        malformed(&bytes);
    }
    let mut bytes = GOLDEN.to_vec();
    bytes[31] |= 2;
    let e = wire::decode(&bytes, &mut CheckerBudget::new(CheckerLimits::default()))
        .expect_err("nonzero high bits");
    assert_eq!(e.kind, ErrorKind::Malformed);
    assert_eq!(e.location.section, Section::Expressions);
    assert_eq!(e.location.node, Some(0));
}

#[test]
fn impossible_lengths_fail_before_reserving_even_one_record() {
    for first in [
        &[0xff, 0xff, 0xff, 0xff][..],
        &[5, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0x0f],
        &[4, 0, 0, 0, 1, 0, 0, 0],
    ] {
        let mut bytes = GOLDEN.to_vec();
        bytes.splice(16..21, first.iter().copied());
        let mut budget = CheckerBudget::new(CheckerLimits {
            max_allocated_bytes: 0,
            ..CheckerLimits::default()
        });
        let e = wire::decode(&bytes, &mut budget).expect_err("infeasible record count");
        assert_eq!(e.kind, ErrorKind::Malformed, "{e}");
        assert_eq!(budget.allocated_bytes(), 0);
    }
}

#[test]
fn only_the_context_root_can_fit_in_two_bytes() {
    let mut bytes = GOLDEN[..21].to_vec(); // header and empty declarations
    bytes.extend_from_slice(&[1, 0, 0, 0, 0]); // empty expressions
    bytes.extend_from_slice(&[5, 0, 0, 0, 2, 0, 0, 1, 1]); // two contexts, four record bytes
    let mut budget = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 0,
        ..CheckerLimits::default()
    });
    let err = wire::decode(&bytes, &mut budget).expect_err("short non-root context");
    assert_eq!(err.kind, ErrorKind::Malformed);
    assert_eq!(err.location.section, Section::Contexts);
    assert_eq!(budget.allocated_bytes(), 0);
}

#[test]
fn self_proof_reference_has_step_and_byte_location() {
    let mut bytes = GOLDEN.to_vec();
    bytes[40] += 1;
    bytes[50] = 3; // Sym(0) in step 0
    bytes.push(0);
    let err = wire::decode(&bytes, &mut CheckerBudget::new(CheckerLimits::default()))
        .expect_err("self reference");
    assert_eq!(err.kind, ErrorKind::Malformed);
    assert_eq!(err.location.step, Some(0));
    assert_eq!(err.location.byte_offset, Some(51));
}

#[test]
fn exact_limits_succeed_and_every_tighter_limit_exhausts_not_refutes() {
    let c = fixture();
    let expected = expected(&c);
    let checked = verify(&expected, GOLDEN, CheckerLimits::default()).expect("sufficient budget");
    let exact = CheckerLimits {
        max_certificate_bytes: GOLDEN.len(),
        max_expressions: 1,
        max_declarations: 0,
        max_contexts: 1,
        max_proofs: 1,
        max_width: 9,
        max_work: checked.budget().work(),
        max_allocated_bytes: checked.budget().allocated_bytes(),
        ..CheckerLimits::default()
    };
    assert_eq!(
        verify(&expected, GOLDEN, exact)
            .expect("exact budget")
            .conclusion(),
        expected.conclusion
    );
    for limits in [
        CheckerLimits {
            max_certificate_bytes: GOLDEN.len() - 1,
            ..exact
        },
        CheckerLimits {
            max_expressions: 0,
            ..exact
        },
        CheckerLimits {
            max_contexts: 0,
            ..exact
        },
        CheckerLimits {
            max_proofs: 0,
            ..exact
        },
        CheckerLimits {
            max_width: 8,
            ..exact
        },
        CheckerLimits {
            max_work: exact.max_work - 1,
            ..exact
        },
        CheckerLimits {
            max_allocated_bytes: exact.max_allocated_bytes - 1,
            ..exact
        },
    ] {
        let err = verify(&expected, GOLDEN, limits).expect_err("budget must bind");
        assert_eq!(err.kind, ErrorKind::BudgetExceeded, "{err}");
    }
}
