//! Tests for independent canonical CNF regeneration (§4c.10) and
//! `Rule::BooleanRefutation` / mixed `OneSidedAbstraction` + `Refute`.
use std::num::NonZeroU16;

use ir_cert_check::array::ArrayRule;
use ir_cert_check::circuit::{BooleanRefutation, encode_roots};
use ir_cert_check::lrat::{LratProof, LratStep};
use ir_cert_check::{
    Certificate, CheckerBudget, CheckerLimits, ContextNode, DeclId, Declaration,
    ErrorKind, ErrorLocation, ExpectedProblem, Expr, ExprId, Judgment, Op, Ownership, ProofId,
    ProofNode, Rule, Section, Sort, TypedDag, verify, wire,
};

fn at() -> ErrorLocation {
    ErrorLocation {
        section: Section::Expressions,
        node: None,
        step: None,
        byte_offset: None,
    }
}

fn bv(w: u16) -> Sort {
    Sort::Bv(NonZeroU16::new(w).expect("nz"))
}

#[test]
fn canonical_cnf_matches_v1_tseitin_shapes_and_degeneracy() {
    let decls = vec![
        Declaration { name: "a".into(), sort: Sort::Bool, ownership: Ownership::ImmutableFormal },
        Declaration { name: "b".into(), sort: Sort::Bool, ownership: Ownership::ImmutableFormal },
    ];
    let exprs = vec![
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(0)), args: vec![] }, // 0: a -> var 2
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(1)), args: vec![] }, // 1: b -> var 3
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(0), ExprId(1)] }, // 2: AND(a,b) -> var 4
        Expr { sort: Sort::Bool, op: Op::Xor, args: vec![ExprId(0), ExprId(1)] }, // 3: XOR(a,b) -> var 5
        Expr { sort: Sort::Bool, op: Op::Ite, args: vec![ExprId(0), ExprId(1), ExprId(0)] }, // 4: ITE -> var 6
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(2), ExprId(3)] }, // 5: root
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(5), ExprId(4)] }, // 6: root
    ];
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let dag = TypedDag::check(&decls, &exprs, &mut budget).expect("dag");
    let cnf = encode_roots(&dag, &[ExprId(6)], &mut budget, at()).expect("encode");
    // Clause 1: [1] (true constant)
    // Var 2 = a, Var 3 = b, Var 4 = AND(2,3) -> [-4,2] [-4,3] [4,-2,-3]
    // Var 5 = XOR(2,3) -> [-5,2,3] [-5,-2,-3] [5,-2,3] [5,2,-3]
    assert_eq!(cnf.clauses[0], vec![1]);
    assert_eq!(cnf.clauses[1], vec![-4, 2]);
    assert_eq!(cnf.clauses[2], vec![-4, 3]);
    assert_eq!(cnf.clauses[3], vec![4, -2, -3]);
    assert_eq!(cnf.clauses[4], vec![-5, 2, 3]);
    assert_eq!(cnf.clauses[5], vec![-5, -2, -3]);
    assert_eq!(cnf.clauses[6], vec![5, -2, 3]);
    assert_eq!(cnf.clauses[7], vec![5, 2, -3]);
    // Postorder DFS visits node 5 = AND(4, 5) -> var 6 before node 4 = ITE(2, 3, 2) -> var 7.
    assert_eq!(cnf.clauses[8], vec![-6, 4]);
    assert_eq!(cnf.clauses[9], vec![-6, 5]);
    assert_eq!(cnf.clauses[10], vec![6, -4, -5]);
    assert_eq!(cnf.clauses[11], vec![-2, -3, 7]);
    assert_eq!(cnf.clauses[12], vec![-2, 3, -7]);
    assert_eq!(cnf.clauses[13], vec![2, -2, 7]);
    assert_eq!(cnf.clauses[14], vec![2, 2, -7]);
    // Last clause is root unit.
    assert_eq!(cnf.clauses.last(), Some(&vec![8]));
    assert_eq!(cnf.num_vars, 8);
}

#[test]
fn nontrivial_tseitin_refutation_and_rejections() {
    // `(a || b) && (!a) && (!b)` -> fresh Tseitin gate variables, real RUP refutation!
    let decls = vec![
        Declaration { name: "a".into(), sort: Sort::Bool, ownership: Ownership::ImmutableFormal },
        Declaration { name: "b".into(), sort: Sort::Bool, ownership: Ownership::ImmutableFormal },
    ];
    let exprs = vec![
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(0)), args: vec![] }, // 0: a (var 2)
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(1)), args: vec![] }, // 1: b (var 3)
        Expr { sort: Sort::Bool, op: Op::Or, args: vec![ExprId(0), ExprId(1)] }, // 2: !AND(-2,-3) (var 4)
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(0)] },   // 3: -2
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(1)] },   // 4: -3
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(2), ExprId(3)] }, // 5: AND(-4,-2) (var 5)
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(5), ExprId(4)] }, // 6: AND(5,-3) (var 6)
    ];
    let mut b = CheckerBudget::new(CheckerLimits::default());
    let dag = TypedDag::check(&decls, &exprs, &mut b).expect("dag");
    let cnf = encode_roots(&dag, &[ExprId(6)], &mut b, at()).expect("cnf");
    assert_eq!(cnf.num_vars, 6);
    // Clauses:
    //  1: [1]
    //  2..=4: var 4 = AND(-2, -3): [-4,-2], [-4,-3], [4,2,3]
    //  5..=7: var 5 = AND(-4, -2): [-5,-4], [-5,-2], [5,4,2]
    //  8..=10: var 6 = AND(5, -3): [-6,5], [-6,-3], [6,-5,3]
    //  11: [6]
    let proof = LratProof {
        num_vars: 6,
        steps: vec![LratStep::AddRup {
            id: 12,
            clause: vec![],
            // 11->6, 8->5, 9->-3, 5->-4, 6->-2, 4->conflict!
            hints: vec![11, 8, 9, 5, 6, 4],
        }],
    };
    let cert = Certificate {
        declarations: decls.clone(),
        expressions: exprs.clone(),
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode {
            conclusion: Judgment::Refutation { formula: ExprId(6) },
            rule: Rule::BooleanRefutation(BooleanRefutation { lrat: proof }),
        }],
    };
    let bytes = wire::encode(&cert).expect("encode");
    let expected = ExpectedProblem {
        declarations: &cert.declarations,
        expressions: &cert.expressions,
        contexts: &cert.contexts,
        conclusion: &cert.proofs[0].conclusion,
    };
    verify(&expected, &bytes, CheckerLimits::default()).expect("nontrivial Tseitin refutation");

    // Reject num_vars < cnf.num_vars.
    let mut low_vars = cert.clone();
    low_vars.proofs[0].rule = Rule::BooleanRefutation(BooleanRefutation {
        lrat: LratProof { num_vars: 5, steps: vec![] },
    });
    assert_eq!(
        verify(&expected, &wire::encode(&low_vars).expect("enc"), CheckerLimits::default())
            .expect_err("low vars")
            .kind,
        ErrorKind::InvalidRule
    );

    // Reject unsupported Op::Udiv in canonical circuit profile V1.
    let b8 = bv(8);
    let udecls = vec![Declaration { name: "x".into(), sort: b8, ownership: Ownership::ImmutableFormal }];
    let uexprs = vec![
        Expr { sort: b8, op: Op::Var(DeclId(0)), args: vec![] },
        Expr { sort: b8, op: Op::Udiv, args: vec![ExprId(0), ExprId(0)] },
        Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(1), ExprId(0)] },
    ];
    let mut ub = CheckerBudget::new(CheckerLimits::default());
    let udag = TypedDag::check(&udecls, &uexprs, &mut ub).expect("udag");
    assert_eq!(
        encode_roots(&udag, &[ExprId(2)], &mut ub, at()).expect_err("udiv unsupported").kind,
        ErrorKind::InvalidRule
    );

    // Two distinct Var(DeclId(0)) nodes must share one SAT variable, so `x && !x` is UNSAT.
    let ddecls = vec![Declaration { name: "x".into(), sort: Sort::Bool, ownership: Ownership::ImmutableFormal }];
    let dexprs = vec![
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(0)), args: vec![] }, // 0: x
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(0)), args: vec![] }, // 1: duplicate x
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(1)] },   // 2: !x
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(0), ExprId(2)] }, // 3: x && !x
    ];
    let mut db = CheckerBudget::new(CheckerLimits::default());
    let ddag = TypedDag::check(&ddecls, &dexprs, &mut db).expect("ddag");
    let dcnf = encode_roots(&ddag, &[ExprId(3)], &mut db, at()).expect("dcnf");
    assert_eq!(dcnf.num_vars, 2);
    assert_eq!(dcnf.clauses, vec![vec![1], vec![-1]]);

    // Non-Boolean root must fail in encode_roots, and max_circuit_vars=0 must fail on constant false.
    let bdecls = vec![Declaration { name: "w".into(), sort: bv(2), ownership: Ownership::ImmutableFormal }];
    let bexprs = vec![Expr { sort: bv(2), op: Op::Var(DeclId(0)), args: vec![] }];
    let mut bb = CheckerBudget::new(CheckerLimits::default());
    let bdag = TypedDag::check(&bdecls, &bexprs, &mut bb).expect("bdag");
    assert_eq!(
        encode_roots(&bdag, &[ExprId(0)], &mut bb, at()).expect_err("non-bool root").kind,
        ErrorKind::InvalidRule
    );
    let mut zero_vars = CheckerBudget::new(CheckerLimits {
        max_circuit_vars: 0,
        ..CheckerLimits::default()
    });
    let fexprs = vec![Expr { sort: Sort::Bool, op: Op::Bool(false), args: vec![] }];
    let fdag = TypedDag::check(&[], &fexprs, &mut zero_vars).expect("fdag");
    assert_eq!(
        encode_roots(&fdag, &[ExprId(0)], &mut zero_vars, at()).expect_err("zero vars").kind,
        ErrorKind::BudgetExceeded
    );

    // Ule(a, b) must allocate b before a, matching Not(Ult(b, a)) bit-for-bit.
    let ule_decls = vec![
        Declaration { name: "a".into(), sort: bv(1), ownership: Ownership::ImmutableFormal },
        Declaration { name: "b".into(), sort: bv(1), ownership: Ownership::ImmutableFormal },
    ];
    let ule_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] },
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] },
        Expr { sort: Sort::Bool, op: Op::Ule, args: vec![ExprId(0), ExprId(1)] },
    ];
    let not_ult_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] },
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] },
        Expr { sort: Sort::Bool, op: Op::Ult, args: vec![ExprId(1), ExprId(0)] },
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(2)] },
    ];
    let mut b1 = CheckerBudget::new(CheckerLimits::default());
    let mut b2 = CheckerBudget::new(CheckerLimits::default());
    let c1 = encode_roots(&TypedDag::check(&ule_decls, &ule_exprs, &mut b1).expect("d1"), &[ExprId(2)], &mut b1, at()).expect("c1");
    let c2 = encode_roots(&TypedDag::check(&ule_decls, &not_ult_exprs, &mut b2).expect("d2"), &[ExprId(3)], &mut b2, at()).expect("c2");
    assert_eq!(c1, c2);

    // Shared `[Ule(a,b), Ult(b,a)]` must share the underlying `Ult(b,a)` literal (5 vars, not 7).
    let shared_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] },
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] },
        Expr { sort: Sort::Bool, op: Op::Ule, args: vec![ExprId(0), ExprId(1)] },
        Expr { sort: Sort::Bool, op: Op::Ult, args: vec![ExprId(1), ExprId(0)] },
    ];
    let prod_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] },
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] },
        Expr { sort: Sort::Bool, op: Op::Ult, args: vec![ExprId(1), ExprId(0)] },
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(2)] },
    ];
    let mut bs = CheckerBudget::new(CheckerLimits::default());
    let mut bp = CheckerBudget::new(CheckerLimits::default());
    let cs = encode_roots(&TypedDag::check(&ule_decls, &shared_exprs, &mut bs).expect("ds"), &[ExprId(2), ExprId(3)], &mut bs, at()).expect("cs");
    let cp = encode_roots(&TypedDag::check(&ule_decls, &prod_exprs, &mut bp).expect("dp"), &[ExprId(3), ExprId(2)], &mut bp, at()).expect("cp");
    assert_eq!(cs.num_vars, 5);
    assert_eq!(cs, cp);

    // Aliased declaration nodes `[Ule(a,b), Ult(b',a)]` must also share `Ult(b,a)` (5 vars).
    let aliased_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] }, // 0: a
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] }, // 1: b
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] }, // 2: b' (alias of DeclId(1))
        Expr { sort: Sort::Bool, op: Op::Ule, args: vec![ExprId(0), ExprId(1)] },
        Expr { sort: Sort::Bool, op: Op::Ult, args: vec![ExprId(2), ExprId(0)] },
    ];
    let mut ba = CheckerBudget::new(CheckerLimits::default());
    let ca = encode_roots(&TypedDag::check(&ule_decls, &aliased_exprs, &mut ba).expect("da"), &[ExprId(3), ExprId(4)], &mut ba, at()).expect("ca");
    assert_eq!(ca.num_vars, 5);
    assert_eq!(ca, cp);

    // Zero-width identity extension `[Ule(a,b), Ult(ZeroExtend(0,b),a)]` also shares (5 vars).
    let zext_exprs = vec![
        Expr { sort: bv(1), op: Op::Var(DeclId(0)), args: vec![] }, // 0: a
        Expr { sort: bv(1), op: Op::Var(DeclId(1)), args: vec![] }, // 1: b
        Expr { sort: bv(1), op: Op::ZeroExtend(0), args: vec![ExprId(1)] }, // 2: zext(0, b)
        Expr { sort: Sort::Bool, op: Op::Ule, args: vec![ExprId(0), ExprId(1)] },
        Expr { sort: Sort::Bool, op: Op::Ult, args: vec![ExprId(2), ExprId(0)] },
    ];
    let mut bz = CheckerBudget::new(CheckerLimits::default());
    let cz = encode_roots(&TypedDag::check(&ule_decls, &zext_exprs, &mut bz).expect("dz"), &[ExprId(3), ExprId(4)], &mut bz, at()).expect("cz");
    assert_eq!(cz.num_vars, 5);
    assert_eq!(cz, cp);
}

#[test]
fn boolean_refutation_and_array_reduction_composition() {
    // Pure contradiction: `x && !x` (var 2 is x, AND(2, -2) simplifies to FALSE = -1!).
    // Canonical CNF:
    //   1: [1]
    //   2: [-1]
    // Empty clause derived directly by RUP hints [1, 2]!
    let decls = vec![Declaration {
        name: "x".into(),
        sort: Sort::Bool,
        ownership: Ownership::ImmutableFormal,
    }];
    let exprs = vec![
        Expr { sort: Sort::Bool, op: Op::Var(DeclId(0)), args: vec![] }, // 0: x
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(0)] },   // 1: !x
        Expr { sort: Sort::Bool, op: Op::And, args: vec![ExprId(0), ExprId(1)] }, // 2: x && !x
    ];
    let proof = LratProof {
        num_vars: 2,
        steps: vec![LratStep::AddRup {
            id: 3,
            clause: vec![],
            hints: vec![1, 2],
        }],
    };
    let cert = Certificate {
        declarations: decls.clone(),
        expressions: exprs.clone(),
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode {
            conclusion: Judgment::Refutation { formula: ExprId(2) },
            rule: Rule::BooleanRefutation(BooleanRefutation { lrat: proof }),
        }],
    };
    let bytes = wire::encode(&cert).expect("encode");
    let expected = ExpectedProblem {
        declarations: &cert.declarations,
        expressions: &cert.expressions,
        contexts: &cert.contexts,
        conclusion: &cert.proofs[0].conclusion,
    };
    verify(&expected, &bytes, CheckerLimits::default()).expect("boolean refutation passes");

    // Mutate hint (omit clause 2 -> missing root unit) -> rejected!
    let mut bad = cert.clone();
    bad.proofs[0].rule = Rule::BooleanRefutation(BooleanRefutation {
        lrat: LratProof {
            num_vars: 2,
            steps: vec![LratStep::AddRup {
                id: 3,
                clause: vec![],
                hints: vec![1],
            }],
        },
    });
    let bad_bytes = wire::encode(&bad).expect("encode bad");
    assert_eq!(
        verify(&expected, &bad_bytes, CheckerLimits::default()).expect_err("missing root").kind,
        ErrorKind::InvalidRule
    );

    // Mixed array + Boolean refutation via OneSidedAbstraction + Refute:
    //   from: A[i] != A[i] -> abstract A[i] to fresh `r` -> `r != r` -> BooleanRefutation!
    let a_sort = Sort::Array {
        index: NonZeroU16::new(4).expect("nz"),
        value: NonZeroU16::new(4).expect("nz"),
    };
    let b4 = bv(4);
    let adecls = vec![
        Declaration { name: "A".into(), sort: a_sort, ownership: Ownership::ImmutableFormal },
        Declaration { name: "i".into(), sort: b4, ownership: Ownership::ImmutableFormal },
        Declaration { name: "r".into(), sort: b4, ownership: Ownership::Auxiliary },
    ];
    let aexprs = vec![
        Expr { sort: a_sort, op: Op::Var(DeclId(0)), args: vec![] },             // 0: A
        Expr { sort: b4, op: Op::Var(DeclId(1)), args: vec![] },                 // 1: i
        Expr { sort: b4, op: Op::Var(DeclId(2)), args: vec![] },                 // 2: r
        Expr { sort: b4, op: Op::Select, args: vec![ExprId(0), ExprId(1)] },     // 3: A[i]
        Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(3), ExprId(3)] }, // 4: A[i] == A[i]
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(4)] },           // 5: from: A[i] != A[i]
        Expr { sort: Sort::Bool, op: Op::Eq, args: vec![ExprId(2), ExprId(2)] }, // 6: r == r
        Expr { sort: Sort::Bool, op: Op::Not, args: vec![ExprId(6)] },           // 7: to: r != r
    ];
    // For `to = !(r == r)`: var 2..=5 = r; Eq(r,r) simplifies to T (1); Not(T) = F (-1).
    let mut b = CheckerBudget::new(CheckerLimits::default());
    let adag = TypedDag::check(&adecls, &aexprs, &mut b).expect("adag");
    let acnf = encode_roots(&adag, &[ExprId(7)], &mut b, at()).expect("acnf");
    assert_eq!(acnf.clauses, vec![vec![1], vec![-1]]);

    let acert = Certificate {
        declarations: adecls,
        expressions: aexprs,
        contexts: vec![ContextNode::Root],
        proofs: vec![
            ProofNode {
                conclusion: Judgment::SatPreserving { from: ExprId(5), to: ExprId(7) },
                rule: Rule::Array(ArrayRule::OneSidedAbstraction {
                    replacements: vec![(ExprId(3), DeclId(2))],
                    retained: vec![],
                }),
            },
            ProofNode {
                conclusion: Judgment::Refutation { formula: ExprId(7) },
                rule: Rule::BooleanRefutation(BooleanRefutation {
                    lrat: LratProof {
                        num_vars: acnf.num_vars,
                        steps: vec![LratStep::AddRup {
                            id: 3,
                            clause: vec![],
                            hints: vec![1, 2],
                        }],
                    },
                }),
            },
            ProofNode {
                conclusion: Judgment::Refutation { formula: ExprId(5) },
                rule: Rule::Refute(ProofId(0), ProofId(1)),
            },
        ],
    };
    let abytes = wire::encode(&acert).expect("encode mixed");
    let aexp = ExpectedProblem {
        declarations: &acert.declarations,
        expressions: &acert.expressions,
        contexts: &acert.contexts,
        conclusion: &acert.proofs[2].conclusion,
    };
    verify(&aexp, &abytes, CheckerLimits::default()).expect("mixed array + boolean refutation passes");

    // Array expression directly passed to BooleanRefutation MUST fail!
    let mut direct_arr = acert;
    direct_arr.proofs = vec![ProofNode {
        conclusion: Judgment::Refutation { formula: ExprId(5) },
        rule: Rule::BooleanRefutation(BooleanRefutation {
            lrat: LratProof { num_vars: 10, steps: vec![] },
        }),
    }];
    let db = wire::encode(&direct_arr).expect("encode direct");
    let dexp = ExpectedProblem {
        declarations: &direct_arr.declarations,
        expressions: &direct_arr.expressions,
        contexts: &direct_arr.contexts,
        conclusion: &direct_arr.proofs[0].conclusion,
    };
    assert_eq!(
        verify(&dexp, &db, CheckerLimits::default()).expect_err("array in pure circuit").kind,
        ErrorKind::InvalidRule
    );
}
