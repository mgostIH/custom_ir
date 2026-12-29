//! Hand-constructed positive and adversarial tests for array rules (§4c.9)
//! and standalone LRAT verification (§4c.11).
use std::num::NonZeroU16;

use ir_cert_check::array::ArrayRule;
use ir_cert_check::lrat::{LratProof, LratStep, RatHint, verify_unsat};
use ir_cert_check::{
    Certificate, CheckerBudget, CheckerLimits, ContextId, ContextNode, DeclId, Declaration,
    ErrorKind, ErrorLocation, ExpectedProblem, Expr, ExprId, Judgment, Op, Ownership, ProofId,
    ProofNode, Rule, Section, Sort, verify, wire,
};

fn bv(w: u16) -> Sort {
    Sort::Bv(NonZeroU16::new(w).expect("nonzero width"))
}

fn arr(i: u16, v: u16) -> Sort {
    Sort::Array {
        index: NonZeroU16::new(i).expect("nonzero index"),
        value: NonZeroU16::new(v).expect("nonzero value"),
    }
}

fn decl(name: &str, sort: Sort, ownership: Ownership) -> Declaration {
    Declaration {
        name: name.into(),
        sort,
        ownership,
    }
}

fn expr(sort: Sort, op: Op, args: Vec<ExprId>) -> Expr {
    Expr { sort, op, args }
}

fn check_cert(cert: &Certificate) -> Result<(), ir_cert_check::CheckError> {
    let bytes = wire::encode(cert)?;
    let last = cert.proofs.last().expect("proof root");
    let expected = ExpectedProblem {
        declarations: &cert.declarations,
        expressions: &cert.expressions,
        contexts: &cert.contexts,
        conclusion: &last.conclusion,
    };
    verify(&expected, &bytes, CheckerLimits::default()).map(|_| ())
}

#[test]
fn array_rules_one_through_five_positive_and_negative() {
    let a_sort = arr(8, 8);
    let b8 = bv(8);
    let declarations = vec![
        decl("A", a_sort, Ownership::ImmutableFormal),
        decl("B", a_sort, Ownership::ImmutableFormal),
        decl("i", b8, Ownership::ImmutableFormal),
        decl("j", b8, Ownership::ImmutableFormal),
        decl("v", b8, Ownership::ImmutableFormal),
        decl("g", Sort::Bool, Ownership::ImmutableFormal),
    ];
    let e = vec![
        expr(a_sort, Op::Var(DeclId(0)), vec![]),               // 0: A
        expr(a_sort, Op::Var(DeclId(1)), vec![]),               // 1: B
        expr(b8, Op::Var(DeclId(2)), vec![]),                   // 2: i
        expr(b8, Op::Var(DeclId(3)), vec![]),                   // 3: j
        expr(b8, Op::Var(DeclId(4)), vec![]),                   // 4: v
        expr(Sort::Bool, Op::Var(DeclId(5)), vec![]),           // 5: g
        expr(a_sort, Op::Store, vec![ExprId(0), ExprId(2), ExprId(4)]), // 6: store(A,i,v)
        expr(b8, Op::Select, vec![ExprId(6), ExprId(3)]),       // 7: select(store(A,i,v),j)
        expr(Sort::Bool, Op::Eq, vec![ExprId(2), ExprId(3)]),   // 8: i == j
        expr(b8, Op::Select, vec![ExprId(0), ExprId(3)]),       // 9: select(A,j)
        expr(b8, Op::Ite, vec![ExprId(8), ExprId(4), ExprId(9)]), // 10: ite(i==j, v, select(A,j))
        expr(a_sort, Op::ConstArray, vec![ExprId(4)]),          // 11: const(v)
        expr(b8, Op::Select, vec![ExprId(11), ExprId(2)]),      // 12: select(const(v), i)
        expr(a_sort, Op::Ite, vec![ExprId(5), ExprId(0), ExprId(1)]), // 13: ite(g, A, B)
        expr(b8, Op::Select, vec![ExprId(13), ExprId(2)]),      // 14: select(ite(g,A,B), i)
        expr(b8, Op::Select, vec![ExprId(0), ExprId(2)]),       // 15: select(A, i)
        expr(b8, Op::Select, vec![ExprId(1), ExprId(2)]),       // 16: select(B, i)
        expr(b8, Op::Ite, vec![ExprId(5), ExprId(15), ExprId(16)]), // 17: ite(g, A[i], B[i])
        expr(Sort::Bool, Op::Eq, vec![ExprId(15), ExprId(9)]),  // 18: A[i] == A[j]
        expr(Sort::Bool, Op::Eq, vec![ExprId(0), ExprId(1)]),   // 19: A == B
        expr(Sort::Bool, Op::Eq, vec![ExprId(15), ExprId(16)]), // 20: A[i] == B[i]
    ];
    let ctx = ContextId(0);
    let cert = Certificate {
        declarations: declarations.clone(),
        expressions: e.clone(),
        contexts: vec![ContextNode::Root],
        proofs: vec![
            ProofNode {
                conclusion: Judgment::TermEq { ctx, lhs: ExprId(7), rhs: ExprId(10) },
                rule: Rule::Array(ArrayRule::ReadOverWriteUncond),
            },
            ProofNode {
                conclusion: Judgment::TermEq { ctx, lhs: ExprId(12), rhs: ExprId(4) },
                rule: Rule::Array(ArrayRule::ConstArray),
            },
            ProofNode {
                conclusion: Judgment::TermEq { ctx, lhs: ExprId(14), rhs: ExprId(17) },
                rule: Rule::Array(ArrayRule::ArrayIte),
            },
            ProofNode {
                conclusion: Judgment::Implies { ctx, premise: ExprId(8), conclusion: ExprId(18) },
                rule: Rule::Array(ArrayRule::ReadConsistency),
            },
            ProofNode {
                conclusion: Judgment::Implies { ctx, premise: ExprId(19), conclusion: ExprId(20) },
                rule: Rule::Array(ArrayRule::EqInstantiation),
            },
        ],
    };
    check_cert(&cert).expect("rules 1..=5 should pass");

    // Negative: ReadConsistency with mismatched arrays (A[i] == B[i] from i == j) must fail.
    let mut bad = cert.clone();
    bad.proofs = vec![ProofNode {
        conclusion: Judgment::Implies { ctx, premise: ExprId(8), conclusion: ExprId(20) },
        rule: Rule::Array(ArrayRule::ReadConsistency),
    }];
    assert_eq!(check_cert(&bad).expect_err("wrong array").kind, ErrorKind::InvalidRule);

    // Negative: ReadOverWriteUncond dropping the guard and claiming select(A,j) unconditionally.
    bad.proofs = vec![ProofNode {
        conclusion: Judgment::TermEq { ctx, lhs: ExprId(7), rhs: ExprId(9) },
        rule: Rule::Array(ArrayRule::ReadOverWriteUncond),
    }];
    assert_eq!(check_cert(&bad).expect_err("missing alias guard").kind, ErrorKind::InvalidRule);

    // Negative: ReadOverWriteUncond wrong branch value.
    bad.proofs = vec![ProofNode {
        conclusion: Judgment::TermEq { ctx, lhs: ExprId(7), rhs: ExprId(17) },
        rule: Rule::Array(ArrayRule::ReadOverWriteUncond),
    }];
    assert_eq!(check_cert(&bad).expect_err("wrong ite").kind, ErrorKind::InvalidRule);
}

#[test]
fn extensionality_requires_fresh_witness_and_sat_direction() {
    let a_sort = arr(8, 8);
    let b8 = bv(8);
    let declarations = vec![
        decl("A", a_sort, Ownership::ImmutableFormal),
        decl("B", a_sort, Ownership::ImmutableFormal),
        decl("k", b8, Ownership::Auxiliary),
        decl("x", b8, Ownership::ImmutableFormal),
    ];
    let e = vec![
        expr(a_sort, Op::Var(DeclId(0)), vec![]),               // 0: A
        expr(a_sort, Op::Var(DeclId(1)), vec![]),               // 1: B
        expr(b8, Op::Var(DeclId(2)), vec![]),                   // 2: k (fresh aux)
        expr(b8, Op::Var(DeclId(3)), vec![]),                   // 3: x
        expr(b8, Op::Select, vec![ExprId(0), ExprId(3)]),       // 4: A[x]
        expr(b8, Op::Select, vec![ExprId(1), ExprId(3)]),       // 5: B[x]
        expr(Sort::Bool, Op::Eq, vec![ExprId(4), ExprId(5)]),   // 6: A[x] == B[x] (from)
        expr(Sort::Bool, Op::Eq, vec![ExprId(0), ExprId(1)]),   // 7: A == B
        expr(b8, Op::Select, vec![ExprId(0), ExprId(2)]),       // 8: A[k]
        expr(b8, Op::Select, vec![ExprId(1), ExprId(2)]),       // 9: B[k]
        expr(Sort::Bool, Op::Eq, vec![ExprId(8), ExprId(9)]),   // 10: A[k] == B[k]
        expr(Sort::Bool, Op::Not, vec![ExprId(10)]),            // 11: A[k] != B[k]
        expr(Sort::Bool, Op::Or, vec![ExprId(7), ExprId(11)]),  // 12: A==B || A[k]!=B[k]
        expr(Sort::Bool, Op::And, vec![ExprId(6), ExprId(12)]), // 13: from && ext
        expr(Sort::Bool, Op::Not, vec![ExprId(13)]),            // 14: negated
    ];
    let good = Certificate {
        declarations,
        expressions: e,
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode {
            conclusion: Judgment::SatPreserving { from: ExprId(6), to: ExprId(13) },
            rule: Rule::Array(ArrayRule::Extensionality {
                left: ExprId(0),
                right: ExprId(1),
                fresh: DeclId(2),
            }),
        }],
    };
    check_cert(&good).expect("fresh extensionality passes");

    // Non-fresh witness (`x` appears in `from`) must fail.
    let mut nonfresh = good.clone();
    nonfresh.declarations[3].ownership = Ownership::Auxiliary;
    nonfresh.expressions[12] = expr(Sort::Bool, Op::Or, vec![ExprId(7), ExprId(11)]);
    nonfresh.proofs[0].rule = Rule::Array(ArrayRule::Extensionality {
        left: ExprId(0),
        right: ExprId(1),
        fresh: DeclId(3),
    });
    assert_eq!(check_cert(&nonfresh).expect_err("nonfresh").kind, ErrorKind::InvalidRule);

    // Reversed SatPreserving direction must fail.
    let mut reversed = good.clone();
    reversed.proofs[0].conclusion = Judgment::SatPreserving { from: ExprId(13), to: ExprId(6) };
    assert_eq!(check_cert(&reversed).expect_err("reversed direction").kind, ErrorKind::InvalidRule);

    // Extensionality cannot conclude TermEq (prevents placing under negation).
    let mut as_eq = good;
    as_eq.proofs[0].conclusion = Judgment::TermEq {
        ctx: ContextId(0),
        lhs: ExprId(12),
        rhs: ExprId(12),
    };
    assert_eq!(check_cert(&as_eq).expect_err("extensionality as TermEq").kind, ErrorKind::InvalidRule);
}

#[test]
fn one_sided_abstraction_positive_and_adversarial() {
    let a_sort = arr(8, 8);
    let b8 = bv(8);
    let declarations = vec![
        decl("A", a_sort, Ownership::ImmutableFormal),
        decl("i", b8, Ownership::ImmutableFormal),
        decl("j", b8, Ownership::ImmutableFormal),
        decl("r", b8, Ownership::Auxiliary),
        decl("v", b8, Ownership::ImmutableFormal),
    ];
    let e = vec![
        expr(a_sort, Op::Var(DeclId(0)), vec![]),               // 0: A
        expr(b8, Op::Var(DeclId(1)), vec![]),                   // 1: i
        expr(b8, Op::Var(DeclId(2)), vec![]),                   // 2: j
        expr(b8, Op::Var(DeclId(3)), vec![]),                   // 3: r (fresh aux)
        expr(b8, Op::Var(DeclId(4)), vec![]),                   // 4: v
        expr(b8, Op::Select, vec![ExprId(0), ExprId(1)]),       // 5: A[i]
        expr(b8, Op::Select, vec![ExprId(0), ExprId(2)]),       // 6: A[j]
        expr(Sort::Bool, Op::Eq, vec![ExprId(5), ExprId(4)]),   // 7: A[i] == v (from)
        expr(Sort::Bool, Op::Eq, vec![ExprId(1), ExprId(2)]),   // 8: i == j
        expr(Sort::Bool, Op::Eq, vec![ExprId(5), ExprId(6)]),   // 9: A[i] == A[j]
        expr(Sort::Bool, Op::Eq, vec![ExprId(3), ExprId(4)]),   // 10: r == v (abs(from))
        expr(Sort::Bool, Op::Eq, vec![ExprId(3), ExprId(6)]),   // 11: r == A[j]
        expr(Sort::Bool, Op::Implies, vec![ExprId(8), ExprId(11)]), // 12: i==j => r==A[j]
        expr(Sort::Bool, Op::And, vec![ExprId(10), ExprId(12)]), // 13: to
        expr(Sort::Bool, Op::Eq, vec![ExprId(3), ExprId(4)]),   // 14: leaked r == v
    ];
    let good = Certificate {
        declarations,
        expressions: e,
        contexts: vec![ContextNode::Root],
        proofs: vec![
            ProofNode {
                conclusion: Judgment::Implies {
                    ctx: ContextId(0),
                    premise: ExprId(8),
                    conclusion: ExprId(9),
                },
                rule: Rule::Array(ArrayRule::ReadConsistency),
            },
            ProofNode {
                conclusion: Judgment::SatPreserving { from: ExprId(7), to: ExprId(13) },
                rule: Rule::Array(ArrayRule::OneSidedAbstraction {
                    replacements: vec![(ExprId(5), DeclId(3))],
                    retained: vec![ProofId(0)],
                }),
            },
        ],
    };
    check_cert(&good).expect("one-sided abstraction with retained lemma passes");

    // Reversed direction rejected.
    let mut rev = good.clone();
    rev.proofs[1].conclusion = Judgment::SatPreserving { from: ExprId(13), to: ExprId(7) };
    assert_eq!(check_cert(&rev).expect_err("reversed").kind, ErrorKind::InvalidRule);

    // Non-fresh replacement variable (already in `from`) rejected.
    let mut nonfresh = good.clone();
    nonfresh.expressions[7] = expr(Sort::Bool, Op::Eq, vec![ExprId(5), ExprId(3)]);
    assert_eq!(check_cert(&nonfresh).expect_err("nonfresh aux").kind, ErrorKind::InvalidRule);

    // Omitting replacement while leaving unabstracted A[i] in `to` rejected.
    let mut mismatched = good.clone();
    mismatched.expressions[10] = expr(Sort::Bool, Op::Eq, vec![ExprId(5), ExprId(4)]);
    assert_eq!(check_cert(&mismatched).expect_err("unreplaced expr").kind, ErrorKind::InvalidRule);

    // Replacing inside `retained` with wrong auxiliary rejected.
    let mut bad_lemma = good;
    bad_lemma.expressions[11] = expr(Sort::Bool, Op::Eq, vec![ExprId(4), ExprId(6)]);
    assert_eq!(check_cert(&bad_lemma).expect_err("wrong replacement").kind, ErrorKind::InvalidRule);

    // Duplicate retained entries exceeding `max_proofs` must succeed in BOTH
    // direct checking and tag-25 wire decoding when within `max_work`.
    let dup_cert = Certificate {
        declarations: vec![],
        expressions: vec![
            expr(Sort::Bool, Op::Bool(true), vec![]),                            // 0: true
            expr(Sort::Bool, Op::Eq, vec![ExprId(0), ExprId(0)]),                // 1: true == true
            expr(Sort::Bool, Op::And, vec![ExprId(0), ExprId(1)]),               // 2: true && (true==true)
            expr(Sort::Bool, Op::And, vec![ExprId(2), ExprId(1)]),               // 3
            expr(Sort::Bool, Op::And, vec![ExprId(3), ExprId(1)]),               // 4: spine of 3 copies
        ],
        contexts: vec![ContextNode::Root],
        proofs: vec![
            ProofNode {
                conclusion: Judgment::TermEq { ctx: ContextId(0), lhs: ExprId(0), rhs: ExprId(0) },
                rule: Rule::Refl,
            },
            ProofNode {
                conclusion: Judgment::SatPreserving { from: ExprId(0), to: ExprId(4) },
                rule: Rule::Array(ArrayRule::OneSidedAbstraction {
                    replacements: vec![],
                    retained: vec![ProofId(0), ProofId(0), ProofId(0)],
                }),
            },
        ],
    };
    let tight_proofs = CheckerLimits {
        max_proofs: 2,
        ..CheckerLimits::default()
    };
    let dup_bytes = wire::encode(&dup_cert).expect("encode dup retained");
    let dup_exp = ExpectedProblem {
        declarations: &dup_cert.declarations,
        expressions: &dup_cert.expressions,
        contexts: &dup_cert.contexts,
        conclusion: &dup_cert.proofs[1].conclusion,
    };
    verify(&dup_exp, &dup_bytes, tight_proofs).expect("tag-25 allows duplicate retained > max_proofs");
}

fn at() -> ErrorLocation {
    ErrorLocation {
        section: Section::Proofs,
        node: None,
        step: None,
        byte_offset: None,
    }
}

#[test]
fn lrat_rup_rat_tautology_delete_and_mutations() {
    // Classic RUP refutation of (1 v 2) & (-1 v 2) & (1 v -2) & (-1 v -2).
    let cnf = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]];
    let rup_proof = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRup {
                id: 5,
                clause: vec![2],
                hints: vec![1, 2],
            },
            LratStep::Delete { ids: vec![1, 2] },
            LratStep::AddRup {
                id: 6,
                clause: vec![],
                hints: vec![5, 3, 4],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&cnf, &rup_proof, &mut budget, at()).expect("valid RUP proof");

    // Deleted clause referenced by hint must fail.
    let bad_del = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRup {
                id: 5,
                clause: vec![2],
                hints: vec![1, 2],
            },
            LratStep::Delete { ids: vec![1] },
            LratStep::AddRup {
                id: 6,
                clause: vec![],
                hints: vec![5, 1, 3, 4],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &bad_del, &mut budget, at()).expect_err("deleted hint").kind,
        ErrorKind::InvalidRule
    );

    // Double deletion must fail.
    let double_del = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::Delete { ids: vec![1, 1] },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &double_del, &mut budget, at()).expect_err("double del").kind,
        ErrorKind::InvalidRule
    );

    // Missing empty clause must fail.
    let incomplete = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRup {
            id: 5,
            clause: vec![2],
            hints: vec![1, 2],
        }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &incomplete, &mut budget, at()).expect_err("no empty").kind,
        ErrorKind::InvalidRule
    );

    // RAT addition with multiple opposite-pivot clauses, including one tautological resolvent.
    // On UNSAT CNF:
    //   1: [-1, 2]
    //   2: [-1, -2, 3]   (resolvent with [1, 2] contains 2 and -2 -> tautology)
    //   3: [2]
    //   4: [-2]
    // Add RAT clause 5 = [1, 2] on pivot 1:
    //   - against 1: resolvent is [2], negated assumes -2, clause 3 ([2]) contradicts immediately
    //   - against 2: resolvent is [2, -2, 3], tautology (hints must be empty)
    let rat_unsat = vec![vec![-1, 2], vec![-1, -2, 3], vec![2], vec![-2]];
    let rat_unsat_proof = LratProof {
        num_vars: 3,
        steps: vec![
            LratStep::AddRat {
                id: 5,
                clause: vec![1, 2],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![
                    RatHint { clause_id: 1, hints: vec![3] },
                    RatHint { clause_id: 2, hints: vec![] },
                ],
            },
            LratStep::AddRup {
                id: 6,
                clause: vec![],
                hints: vec![3, 4],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&rat_unsat, &rat_unsat_proof, &mut budget, at()).expect("valid RAT refutation");

    // Soundness check: on SAT CNF without clause 3, RAT with bogus hint [4] on resolvent [2] fails!
    let rat_sat = vec![vec![-1, 2], vec![-1, -2, 3], vec![-2], vec![-1]];
    let bogus_rat = LratProof {
        num_vars: 3,
        steps: vec![
            LratStep::AddRat {
                id: 5,
                clause: vec![1, 2],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![
                    RatHint { clause_id: 1, hints: vec![3] },
                    RatHint { clause_id: 2, hints: vec![] },
                    RatHint { clause_id: 4, hints: vec![3] },
                ],
            },
            LratStep::AddRup {
                id: 6,
                clause: vec![],
                hints: vec![3, 4, 5],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&rat_sat, &bogus_rat, &mut budget, at()).expect_err("bogus SAT RAT").kind,
        ErrorKind::InvalidRule
    );

    // Omitting clause 2 from RAT coverage must fail!
    let mut missing_rat = rat_unsat_proof.clone();
    missing_rat.steps[0] = LratStep::AddRat {
        id: 5,
        clause: vec![1, 2],
        pivot: 1,
        rup_hints: vec![],
        rat_hints: vec![RatHint { clause_id: 1, hints: vec![3] }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&rat_unsat, &missing_rat, &mut budget, at()).expect_err("omitted RAT").kind,
        ErrorKind::InvalidRule
    );

    // Non-empty hints on tautological resolvent must fail.
    let mut bad_taut = rat_unsat_proof.clone();
    bad_taut.steps[0] = LratStep::AddRat {
        id: 5,
        clause: vec![1, 2],
        pivot: 1,
        rup_hints: vec![],
        rat_hints: vec![
            RatHint { clause_id: 1, hints: vec![3] },
            RatHint { clause_id: 2, hints: vec![3] },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&rat_unsat, &bad_taut, &mut budget, at()).expect_err("taut hints").kind,
        ErrorKind::InvalidRule
    );

    // Wrong hint ID / changed propagation hint must fail.
    let mut bad_hint = rup_proof.clone();
    bad_hint.steps[0] = LratStep::AddRup {
        id: 5,
        clause: vec![2],
        hints: vec![3, 4],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &bad_hint, &mut budget, at()).expect_err("wrong hint").kind,
        ErrorKind::InvalidRule
    );

    // Corrupted literal exceeding num_vars must fail.
    let bad_lit = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRup {
            id: 5,
            clause: vec![3],
            hints: vec![],
        }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &bad_lit, &mut budget, at()).expect_err("oob lit").kind,
        ErrorKind::Malformed
    );

    // Resource limits: tight hint limit rejects with BudgetExceeded.
    let mut tight = CheckerBudget::new(CheckerLimits {
        max_lrat_hints: 2,
        ..CheckerLimits::default()
    });
    assert_eq!(
        verify_unsat(&cnf, &rup_proof, &mut tight, at()).expect_err("hint limit").kind,
        ErrorKind::BudgetExceeded
    );

    // Sparse gap ID (1_900_000) succeeds without dense Vec allocation blowup!
    let sparse_proof = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRup {
                id: 1_900_000,
                clause: vec![2],
                hints: vec![1, 2],
            },
            LratStep::AddRup {
                id: 1_900_001,
                clause: vec![],
                hints: vec![1_900_000, 3, 4],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&cnf, &sparse_proof, &mut budget, at()).expect("sparse IDs must succeed");

    // Tautological original clause [1, -1, 2, -2] yields tautological resolvent [2, -2]
    // with [1] on pivot 1, so empty hints are accepted; [1, -1] may also be omitted from occ.
    let taut_orig = vec![vec![1, -1, 2, -2], vec![2], vec![-2]];
    let taut_proof = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRat {
                id: 4,
                clause: vec![1],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![RatHint { clause_id: 1, hints: vec![] }],
            },
            LratStep::AddRup {
                id: 5,
                clause: vec![],
                hints: vec![2, 3],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&taut_orig, &taut_proof, &mut budget, at())
        .expect("tautological resolvent [2,-2] with empty hint");

    let taut_omitted = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRat {
                id: 4,
                clause: vec![1],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![],
            },
            LratStep::AddRup {
                id: 5,
                clause: vec![],
                hints: vec![2, 3],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&taut_orig, &taut_omitted, &mut budget, at()).expect("taut orig may be omitted");

    // Resolving [1] against tautological original [1, -1] yields non-tautological [1];
    // empty hints must be rejected!
    let taut_unit_res = vec![vec![1, -1], vec![2], vec![-2]];
    let taut_unit_bad = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRat {
                id: 4,
                clause: vec![1],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![RatHint { clause_id: 1, hints: vec![] }],
            },
            LratStep::AddRup {
                id: 5,
                clause: vec![],
                hints: vec![2, 3],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&taut_unit_res, &taut_unit_bad, &mut budget, at())
            .expect_err("non-tautological resolvent [1] requires contradiction")
            .kind,
        ErrorKind::InvalidRule
    );

    // Resolving [1] against tautological original [1, -1, 2] yields non-tautological [1, 2];
    // active unit [-2] does not refute it, while active unit [2] DOES refute it!
    let taut_nontaut_res = vec![vec![1, -1, 2], vec![2], vec![-2]];
    let taut_res_proof = LratProof {
        num_vars: 2,
        steps: vec![
            LratStep::AddRat {
                id: 4,
                clause: vec![1],
                pivot: 1,
                rup_hints: vec![],
                rat_hints: vec![RatHint { clause_id: 1, hints: vec![2] }],
            },
            LratStep::AddRup {
                id: 5,
                clause: vec![],
                hints: vec![2, 3],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&taut_nontaut_res, &taut_res_proof, &mut budget, at())
        .expect("actual resolvent [1,2] refuted by [2]");

    // Trailing hint after conflict must fail.
    let trailing = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRup {
            id: 5,
            clause: vec![],
            hints: vec![1, 2, 99],
        }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&[vec![1], vec![-1]], &trailing, &mut budget, at())
            .expect_err("trailing hint")
            .kind,
        ErrorKind::InvalidRule
    );

    // Even a single empty clause with max_allocated_bytes=100 must fail BudgetExceeded
    // because the first BTreeMap leaf allocates >= 11 ClauseEntry slots.
    let mut single_cap = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 100,
        ..CheckerLimits::default()
    });
    assert_eq!(
        verify_unsat(
            &[vec![]],
            &LratProof { num_vars: 0, steps: vec![] },
            &mut single_cap,
            at()
        )
        .expect_err("first BTreeMap leaf exceeds 100 bytes")
        .kind,
        ErrorKind::BudgetExceeded
    );

    // Split/merge churn: start with 11 empty clauses, then repeat add+delete 100 times
    // under a 7,000-byte allocation cap -> must fail BudgetExceeded!
    let eleven_empty = vec![Vec::<i32>::new(); 11];
    let mut churn_steps = Vec::new();
    for i in 0u32..100 {
        let cid = 12 + i;
        churn_steps.push(LratStep::AddRup {
            id: cid,
            clause: vec![],
            hints: vec![1],
        });
        churn_steps.push(LratStep::Delete { ids: vec![cid] });
    }
    let mut churn_cap = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 7_000,
        ..CheckerLimits::default()
    });
    assert_eq!(
        verify_unsat(
            &eleven_empty,
            &LratProof { num_vars: 0, steps: churn_steps },
            &mut churn_cap,
            at()
        )
        .expect_err("split/merge churn exceeds 7,000 bytes")
        .kind,
        ErrorKind::BudgetExceeded
    );

    // Cascading split churn: 88 empty originals + 100 add/delete cycles under 125,000 B cap.
    let eighty_eight_empty = vec![Vec::<i32>::new(); 88];
    let mut cascade_steps = Vec::new();
    for i in 0u32..100 {
        let cid = 89 + i;
        cascade_steps.push(LratStep::AddRup {
            id: cid,
            clause: vec![],
            hints: vec![1],
        });
        cascade_steps.push(LratStep::Delete { ids: vec![cid] });
    }
    let mut cascade_cap = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 125_000,
        ..CheckerLimits::default()
    });
    assert_eq!(
        verify_unsat(
            &eighty_eight_empty,
            &LratProof { num_vars: 0, steps: cascade_steps },
            &mut cascade_cap,
            at()
        )
        .expect_err("cascading split churn exceeds 125,000 bytes")
        .kind,
        ErrorKind::BudgetExceeded
    );

    // 1,000 empty clauses with max_allocated_bytes=1 must fail BudgetExceeded (not bypass).
    let many_empty = vec![Vec::<i32>::new(); 1000];
    let mut tiny_alloc = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 1,
        ..CheckerLimits::default()
    });
    assert_eq!(
        verify_unsat(
            &many_empty,
            &LratProof { num_vars: 0, steps: vec![] },
            &mut tiny_alloc,
            at()
        )
        .expect_err("node allocation accounted")
        .kind,
        ErrorKind::BudgetExceeded
    );

    // Reject AddRat carrying both rup_hints and rat_hints, and reject pivot != clause[0].
    let both_hints = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRat {
            id: 5,
            clause: vec![1, 2],
            pivot: 1,
            rup_hints: vec![1],
            rat_hints: vec![RatHint { clause_id: 2, hints: vec![] }],
        }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &both_hints, &mut budget, at()).expect_err("both hints").kind,
        ErrorKind::InvalidRule
    );

    let bad_pivot = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRat {
            id: 5,
            clause: vec![1, 2],
            pivot: 2,
            rup_hints: vec![],
            rat_hints: vec![],
        }],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&cnf, &bad_pivot, &mut budget, at()).expect_err("bad pivot").kind,
        ErrorKind::InvalidRule
    );

    // SLR1 alignment: duplicate literal RUP addition `[1, 1]` and tautological
    // RUP addition `[1, -1]` (with empty hints) are valid; hints on `[1, -1]` fail.
    let slr1_dup = LratProof {
        num_vars: 1,
        steps: vec![
            LratStep::AddRup {
                id: 3,
                clause: vec![1, 1],
                hints: vec![1],
            },
            LratStep::AddRup {
                id: 4,
                clause: vec![],
                hints: vec![1, 2],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&[vec![1], vec![-1]], &slr1_dup, &mut budget, at())
        .expect("SLR1 duplicate-literal RUP addition");

    let slr1_taut = LratProof {
        num_vars: 1,
        steps: vec![
            LratStep::AddRup {
                id: 3,
                clause: vec![1, -1],
                hints: vec![],
            },
            LratStep::AddRup {
                id: 4,
                clause: vec![],
                hints: vec![1, 2],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    verify_unsat(&[vec![1], vec![-1]], &slr1_taut, &mut budget, at())
        .expect("SLR1 tautological RUP addition with empty hints");

    let slr1_taut_hints = LratProof {
        num_vars: 1,
        steps: vec![
            LratStep::AddRup {
                id: 3,
                clause: vec![1, -1],
                hints: vec![1],
            },
            LratStep::AddRup {
                id: 4,
                clause: vec![],
                hints: vec![1, 2],
            },
        ],
    };
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        verify_unsat(&[vec![1], vec![-1]], &slr1_taut_hints, &mut budget, at())
            .expect_err("hints on tautological RUP addition")
            .kind,
        ErrorKind::InvalidRule
    );

    // Tag-26 wire decoding must also accept raw duplicate/tautological clauses
    // whose length exceeds `max_lrat_vars` (deduplication happens during replay).
    let wire_dup_cert = Certificate {
        declarations: vec![],
        expressions: vec![expr(Sort::Bool, Op::Bool(false), vec![])],
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode {
            conclusion: Judgment::Refutation { formula: ExprId(0) },
            rule: Rule::BooleanRefutation(ir_cert_check::circuit::BooleanRefutation {
                lrat: LratProof {
                    num_vars: 1,
                    steps: vec![
                        LratStep::AddRup {
                            id: 3,
                            clause: vec![1, 1],
                            hints: vec![1],
                        },
                        LratStep::AddRup {
                            id: 4,
                            clause: vec![1, -1],
                            hints: vec![],
                        },
                        LratStep::AddRup {
                            id: 5,
                            clause: vec![],
                            hints: vec![1, 2],
                        },
                    ],
                },
            }),
        }],
    };
    let wire_dup_bytes = wire::encode(&wire_dup_cert).expect("encode wire_dup");
    let mut wb = CheckerBudget::new(CheckerLimits {
        max_lrat_vars: 1,
        ..CheckerLimits::default()
    });
    let decoded = wire::decode(&wire_dup_bytes, &mut wb).expect("tag-26 decodes raw len 2 with max_lrat_vars=1");
    assert_eq!(decoded, wire_dup_cert);
}
