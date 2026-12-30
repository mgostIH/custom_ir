use ir_cert_check::{
    Certificate, CheckerBudget, CheckerLimits, ContextNode, ErrorKind, Expr, ExprId, Judgment,
    JudgmentChecker, Op, ProofId, ProofNode, Rule, Sort, judgment::Partition, wire,
};

fn formula(op: Op, args: &[u32]) -> Expr {
    Expr {
        sort: Sort::Bool,
        op,
        args: args.iter().copied().map(ExprId).collect(),
    }
}
fn node(conclusion: Judgment, rule: Rule) -> ProofNode {
    ProofNode { conclusion, rule }
}
fn check(c: &Certificate) -> Result<(), ir_cert_check::CheckError> {
    let mut b = CheckerBudget::new(CheckerLimits::default());
    let decoded = wire::decode(&wire::encode(c)?, &mut b)?;
    JudgmentChecker::check(&decoded, &mut b)
}

#[test]
fn indexed_weakening_and_complete_cover_preserve_duplicate_constant_slots() {
    let refute = |i| Judgment::Refutation { formula: ExprId(i) };
    let project = |from, to| Judgment::SatPreserving {
        from: ExprId(from),
        to: ExprId(to),
    };
    let mut c = Certificate {
        declarations: vec![],
        contexts: vec![ContextNode::Root],
        expressions: vec![
            formula(Op::Bool(true), &[]),
            formula(Op::Bool(false), &[]),
            formula(Op::Or, &[1, 1, 1]),
            formula(Op::And, &[0, 0, 0, 2]),
            formula(Op::And, &[0, 0, 1]),
            formula(Op::Or, &[1, 1]),
            formula(Op::And, &[0, 1, 5]),
            formula(Op::And, &[0, 0, 0, 1, 2]),
            formula(Op::And, &[0, 0]),
        ],
        proofs: vec![
            node(refute(1), Rule::RefuteFalse),
            node(project(4, 1), Rule::WeakenConjuncts(vec![2])),
            node(refute(4), Rule::Refute(ProofId(1), ProofId(0))),
            node(project(6, 1), Rule::WeakenConjuncts(vec![1])),
            node(refute(6), Rule::Refute(ProofId(3), ProofId(0))),
            node(project(3, 8), Rule::WeakenConjuncts(vec![1, 2])),
            node(
                refute(7),
                Rule::CompleteCover(vec![
                    Partition {
                        premises: vec![1],
                        violations: vec![0],
                        proof: ProofId(2),
                    },
                    Partition {
                        premises: vec![2],
                        violations: vec![1, 2],
                        proof: ProofId(4),
                    },
                ]),
            ),
        ],
    };
    check(&c).expect("all three occurrences");
    for indices in [vec![1, 1], vec![2, 1], vec![0, 3], vec![1, 99]] {
        c.proofs[5].rule = Rule::WeakenConjuncts(indices);
        assert_eq!(
            check(&c).expect_err("bad conjuncts").kind,
            ErrorKind::InvalidRule
        );
    }
    c.proofs[5].rule = Rule::WeakenConjuncts(vec![1, 2]);
    for ids in [vec![0, 1], vec![1, 1], vec![2, 1], vec![1, 3]] {
        let Rule::CompleteCover(parts) = &mut c.proofs[6].rule else {
            unreachable!()
        };
        parts[1].violations = ids;
        assert_eq!(
            check(&c).expect_err("bad cover").kind,
            ErrorKind::InvalidRule
        );
    }
    let Rule::CompleteCover(parts) = &mut c.proofs[6].rule else {
        unreachable!()
    };
    parts.pop();
    assert_eq!(
        check(&c).expect_err("missing partition").kind,
        ErrorKind::InvalidRule
    );
}
