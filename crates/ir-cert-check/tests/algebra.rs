//! Small raw proofs, independent of any producer or solver arithmetic.
use std::num::NonZeroU16;

use ir_cert_check::exchange::{
    Algebraic, Contradiction, Derivation, ProvenExchange, RowOrigin, WordFact,
};
use ir_cert_check::gf2::{AffineConclusion, AffineEquality, Bit, Gf2Row, Gf2Rule, Gf2System};
use ir_cert_check::modular::{ModAtom, ModRow, ModStep, ModSystem, ResizeRule};
use ir_cert_check::{
    Certificate, CheckedBitVector as Bits, CheckerBudget, CheckerLimits, ContextId, ContextNode,
    DeclId, Declaration, ErrorKind, ExpectedProblem, Expr, ExprId as E, Judgment, JudgmentChecker,
    Op, Ownership, ProofNode, Rule, Sort, verify, wire,
};

fn w(width: u16) -> NonZeroU16 {
    NonZeroU16::new(width).expect("nonzero width")
}
fn bv(width: u16) -> Sort {
    Sort::Bv(w(width))
}
fn bits(width: u16, value: u64) -> Bits {
    let mut bytes = value.to_le_bytes().to_vec();
    bytes.resize(usize::from(width).div_ceil(8), 0);
    Bits::new(w(width), bytes).expect("literal")
}
fn power(width: u16, index: usize) -> Bits {
    let mut bytes = vec![0; usize::from(width).div_ceil(8)];
    bytes[index / 8] |= 1 << (index % 8);
    Bits::new(w(width), bytes).expect("power of two")
}
fn ones(width: u16) -> Bits {
    let mut bytes = vec![255; usize::from(width).div_ceil(8)];
    *bytes.last_mut().expect("width") >>= (8 - width % 8) % 8;
    Bits::new(w(width), bytes).expect("all ones")
}
fn expr(sort: Sort, op: Op, args: &[u32]) -> Expr {
    Expr {
        sort,
        op,
        args: args.iter().copied().map(E).collect(),
    }
}
fn var(sort: Sort, decl: u32) -> Expr {
    expr(sort, Op::Var(DeclId(decl)), &[])
}
fn number(value: Bits) -> Expr {
    expr(Sort::Bv(value.width()), Op::Bits(value), &[])
}
fn boolean(op: Op, args: &[u32]) -> Expr {
    expr(Sort::Bool, op, args)
}
fn cert(vars: &[Sort], expressions: Vec<Expr>, conclusion: Judgment, rule: Rule) -> Certificate {
    Certificate {
        declarations: vars
            .iter()
            .map(|&sort| Declaration {
                name: "x".into(),
                sort,
                ownership: Ownership::ImmutableFormal,
            })
            .collect(),
        expressions,
        contexts: vec![ContextNode::Root],
        proofs: vec![ProofNode { conclusion, rule }],
    }
}
fn expected(c: &Certificate) -> ExpectedProblem<'_> {
    ExpectedProblem {
        declarations: &c.declarations,
        expressions: &c.expressions,
        contexts: &c.contexts,
        conclusion: &c.proofs[0].conclusion,
    }
}
fn accept(c: &Certificate) {
    let bytes = wire::encode(c).expect("encode");
    let problem = expected(c);
    let summary = verify(&problem, &bytes, CheckerLimits::default()).expect("valid proof");
    assert_eq!(summary.conclusion(), problem.conclusion);
    assert_eq!(
        &wire::decode(&bytes, &mut CheckerBudget::new(CheckerLimits::default())).expect("decode"),
        c
    );
}
fn reject(c: &Certificate, kind: ErrorKind) {
    let raw = wire::encode(c).expect("structurally encodable mutant");
    let error = verify(&expected(c), &raw, CheckerLimits::default()).expect_err("forged proof");
    assert_eq!(error.kind, kind, "{error}");
}
fn bit(expr: u32, bit: u16) -> Bit {
    Bit { expr: E(expr), bit }
}
fn affine(left: u32, right: u32, width: u16, atoms: Vec<Bit>) -> AffineEquality {
    AffineEquality {
        assertion: None,
        left: E(left),
        right: E(right),
        conclusion: AffineConclusion::Equal,
        demanded_roots: [left, right]
            .into_iter()
            .flat_map(|x| (0..width).rev().map(move |i| bit(x, i)))
            .collect(),
        shared_atoms: atoms,
    }
}
fn equal(p: AffineEquality, vars: &[Sort], nodes: Vec<Expr>) -> Certificate {
    cert(
        vars,
        nodes,
        Judgment::TermEq {
            ctx: ContextId(0),
            lhs: p.left,
            rhs: p.right,
        },
        Rule::Affine(p),
    )
}
fn linear(c: &mut Certificate) -> &mut Algebraic {
    let Rule::Algebraic(p) = &mut c.proofs[0].rule else {
        panic!("linear proof")
    };
    p
}
fn input(expr: u32, bit: u16) -> RowOrigin {
    RowOrigin::Input { expr: E(expr), bit }
}
fn imported(id: u32, bit: u16) -> RowOrigin {
    RowOrigin::Exchange { id, bit }
}
fn gf(origin: RowOrigin, mask: u64, rhs: bool) -> Gf2Row {
    let rule = if matches!(origin, RowOrigin::Input { .. }) {
        Gf2Rule::PositiveWordEquality
    } else {
        Gf2Rule::LowPrefix
    };
    Gf2Row {
        origin,
        rule,
        coefficients: vec![mask],
        rhs,
    }
}
fn column(expr: u32, source: u16, width: u16, resize: ResizeRule) -> ModAtom {
    ModAtom {
        expr: E(expr),
        source_width: w(source),
        matrix_width: w(width),
        resize,
    }
}
fn step(expr: u32, scale: Bits) -> ModStep {
    ModStep {
        expr: E(expr),
        scale,
        carry_sum: None,
    }
}

#[test]
fn boolean_affine_roots_need_no_bit_vector_width() {
    let c = equal(
        affine(2, 0, 1, vec![bit(0, 0)]),
        &[Sort::Bool],
        vec![
            var(Sort::Bool, 0),
            boolean(Op::Not, &[0]),
            boolean(Op::Not, &[1]),
        ],
    );
    let limits = CheckerLimits {
        max_width: 0,
        ..CheckerLimits::default()
    };
    let bytes = wire::encode(&c).expect("Boolean proof");
    let problem = expected(&c);
    assert_eq!(
        verify(&problem, &bytes, limits)
            .expect("!!p = p")
            .conclusion(),
        problem.conclusion
    );
}

#[test]
fn coincident_selector_requires_the_same_branch_coefficients() {
    let b = bv(3);
    let nodes = vec![
        var(b, 0),
        var(b, 1),
        var(Sort::Bool, 2),
        number(bits(3, 5)),
        number(bits(3, 0)),
        expr(b, Op::BvXor, &[0, 3]),
        expr(b, Op::Ite, &[2, 5, 0]),
        expr(b, Op::Ite, &[2, 3, 4]),
        expr(b, Op::BvXor, &[0, 7]),
    ];
    let p = affine(6, 8, 3, vec![bit(0, 2), bit(2, 0), bit(0, 1), bit(0, 0)]);
    let c = equal(p, &[b, b, Sort::Bool], nodes);
    accept(&c);
    let mut nonlinear = c.clone();
    nonlinear.expressions[5].args[0] = E(1);
    let Rule::Affine(p) = &mut nonlinear.proofs[0].rule else {
        panic!()
    };
    // Visit y, x, then the shared guard. Only the nonlinear ITE atoms are missing.
    p.shared_atoms = vec![
        bit(1, 2),
        bit(0, 2),
        bit(2, 0),
        bit(1, 1),
        bit(0, 1),
        bit(1, 0),
        bit(0, 0),
    ];
    reject(&nonlinear, ErrorKind::InvalidRule);
    let mut missing = c.clone();
    let Rule::Affine(p) = &mut missing.proofs[0].rule else {
        panic!()
    };
    p.demanded_roots.pop();
    reject(&missing, ErrorKind::InvalidRule);
    let mut wrong = c;
    let Rule::Affine(p) = &mut wrong.proofs[0].rule else {
        panic!()
    };
    p.shared_atoms[0].bit = 1;
    reject(&wrong, ErrorKind::InvalidRule);
}

#[test]
fn sign_masks_shifts_and_low_arithmetic_normalize_at_the_demanded_bit() {
    let b = bv(65);
    let nodes = vec![
        var(b, 0),
        number(power(65, 64)),
        expr(b, Op::Ashr, &[0, 1]),
        expr(bv(1), Op::Extract { high: 64, low: 64 }, &[0]),
        expr(b, Op::SignExtend(64), &[3]),
        expr(b, Op::BvAnd, &[4, 1]),
        expr(b, Op::BvAnd, &[2, 1]),
        expr(b, Op::Shl, &[0, 1]),
        expr(b, Op::Lshr, &[0, 1]),
        expr(b, Op::ZeroExtend(64), &[3]),
        expr(b, Op::Add, &[0, 9]),
        expr(b, Op::Sub, &[0, 4]),
        expr(bv(1), Op::Extract { high: 0, low: 0 }, &[10]),
        expr(bv(1), Op::Extract { high: 0, low: 0 }, &[11]),
    ];
    for (a, b, width, atoms) in [
        (2, 4, 65, vec![bit(0, 64)]),
        (5, 6, 65, vec![bit(0, 64)]),
        (7, 8, 65, vec![]),
        (12, 13, 1, vec![bit(0, 0), bit(0, 64)]),
    ] {
        accept(&equal(affine(a, b, width, atoms), &[bv(65)], nodes.clone()));
    }
}

#[test]
fn one_flipped_bit_proves_disequality_but_distinct_coefficients_do_not() {
    let b = bv(3);
    let mut p = affine(2, 0, 3, vec![bit(0, 2), bit(0, 1), bit(0, 0)]);
    p.assertion = Some(E(3));
    p.conclusion = AffineConclusion::Different { bit: 1 };
    let mut c = cert(
        &[b],
        vec![
            var(b, 0),
            number(bits(3, 2)),
            expr(b, Op::BvXor, &[0, 1]),
            boolean(Op::Eq, &[2, 0]),
        ],
        Judgment::Refutation { formula: E(3) },
        Rule::Affine(p),
    );
    accept(&c);
    let Rule::Affine(p) = &mut c.proofs[0].rule else {
        panic!()
    };
    p.conclusion = AffineConclusion::Different { bit: 0 };
    reject(&c, ErrorKind::InvalidRule);
    // Distinct variables differ in linear coefficients without a flipped constant bit.
    let one = bv(1);
    let mut distinct = affine(0, 1, 1, vec![bit(1, 0), bit(0, 0)]);
    distinct.demanded_roots = vec![bit(1, 0), bit(0, 0)];
    distinct.assertion = Some(E(2));
    distinct.conclusion = AffineConclusion::Different { bit: 0 };
    let distinct = cert(
        &[one, one],
        vec![var(one, 0), var(one, 1), boolean(Op::Eq, &[0, 1])],
        Judgment::Refutation { formula: E(2) },
        Rule::Affine(distinct),
    );
    let err = verify(
        &expected(&distinct),
        &wire::encode(&distinct).expect("encode"),
        CheckerLimits::default(),
    )
    .expect_err("distinct variable coefficients");
    assert_eq!(err.kind, ErrorKind::InvalidRule);
    assert_eq!(err.reason, "affine equation differs from normalized bits");
}

#[test]
fn deep_shared_dag_and_exact_work_and_memory_limits() {
    let b = bv(1);
    let mut nodes = vec![var(b, 0)];
    for i in 0..20_000 {
        nodes.push(expr(b, Op::BvNot, &[i]));
    }
    nodes.push(expr(b, Op::BvXor, &[20_000, 20_000]));
    nodes.push(number(bits(1, 0)));
    let c = equal(affine(20_001, 20_002, 1, vec![bit(0, 0)]), &[b], nodes);
    let problem = expected(&c);
    let bytes = wire::encode(&c).expect("wire");
    let summary = verify(&problem, &bytes, CheckerLimits::default()).expect("iterative replay");
    let limits = CheckerLimits {
        max_work: summary.budget().work(),
        max_allocated_bytes: summary.budget().allocated_bytes(),
        ..CheckerLimits::default()
    };
    verify(&problem, &bytes, limits).expect("exact budget");
    for short in [
        CheckerLimits {
            max_work: limits.max_work - 1,
            ..limits
        },
        CheckerLimits {
            max_allocated_bytes: limits.max_allocated_bytes - 1,
            ..limits
        },
    ] {
        assert_eq!(
            verify(&problem, &bytes, short)
                .expect_err("budget must bind")
                .kind,
            ErrorKind::BudgetExceeded
        );
    }
}

fn pinned() -> Certificate {
    let b = bv(3);
    let nodes = vec![
        var(b, 0),
        number(bits(3, 0)),
        number(bits(3, 1)),
        boolean(Op::Eq, &[0, 1]),
        boolean(Op::Eq, &[0, 2]),
        boolean(Op::And, &[3, 4]),
        boolean(Op::Not, &[3]),
        boolean(Op::And, &[6, 4]),
    ];
    let system = Gf2System {
        round: 1,
        columns: vec![bit(0, 0)],
        rows: vec![gf(input(3, 0), 1, false), gf(input(4, 0), 1, true)],
    };
    cert(
        &[b],
        nodes,
        Judgment::Refutation { formula: E(5) },
        Rule::Algebraic(Algebraic {
            exchanges: vec![],
            contradiction: Contradiction::Gf2 {
                system,
                lambda: vec![3],
            },
        }),
    )
}

#[test]
fn gf_replays_both_rows_even_when_forged_rhs_changes_cancel() {
    let c = pinned();
    accept(&c);
    for i in 0..6 {
        let mut mutant = c.clone();
        let Contradiction::Gf2 { system, lambda } = &mut linear(&mut mutant).contradiction else {
            panic!()
        };
        match i {
            0 => {
                system.rows[0].rhs ^= true;
                system.rows[1].rhs ^= true;
            }
            1 => lambda[0] ^= 1,
            2 => system.columns[0].bit = 1,
            3 => {
                let b = bv(1);
                let mut two_col = cert(
                    &[b, b],
                    vec![
                        var(b, 0),
                        var(b, 1),
                        number(bits(1, 0)),
                        number(bits(1, 1)),
                        boolean(Op::Eq, &[0, 2]),
                        boolean(Op::Eq, &[0, 1]),
                        boolean(Op::Eq, &[1, 3]),
                        boolean(Op::And, &[4, 5]),
                        boolean(Op::And, &[7, 6]),
                    ],
                    Judgment::Refutation { formula: E(8) },
                    Rule::Algebraic(Algebraic {
                        exchanges: vec![],
                        contradiction: Contradiction::Gf2 {
                            system: Gf2System {
                                round: 1,
                                columns: vec![bit(0, 0), bit(1, 0)],
                                rows: vec![
                                    gf(input(4, 0), 1, false),
                                    gf(input(5, 0), 3, false),
                                    gf(input(6, 0), 2, true),
                                ],
                            },
                            lambda: vec![7],
                        },
                    }),
                );
                accept(&two_col);
                let Contradiction::Gf2 { system, .. } = &mut linear(&mut two_col).contradiction
                else {
                    panic!()
                };
                system.columns[1] = system.columns[0];
                let err = verify(&expected(&two_col), &wire::encode(&two_col).expect("encode"), CheckerLimits::default()).expect_err("duplicate column");
                assert_eq!(err.kind, ErrorKind::InvalidRule);
                assert!(err.reason.contains("duplicate"), "{err:?}");
                continue;
            }
            4 => mutant.proofs[0].conclusion = Judgment::Refutation { formula: E(7) }, // SAT: x != 0, x = 1
            _ => system.rows[0].origin = input(3, 3),
        }
        reject(&mutant, ErrorKind::InvalidRule);
    }
}

#[test]
fn direct_check_enforces_row_limits_for_gf2_and_modular() {
    let limits = CheckerLimits {
        max_proofs: 1,
        ..CheckerLimits::default()
    };
    let mut budget = CheckerBudget::new(limits);
    assert_eq!(
        JudgmentChecker::check(&pinned(), &mut budget)
            .expect_err("GF row cap")
            .kind,
        ErrorKind::BudgetExceeded
    );
    let b = bv(8);
    let mut c = modular(
        vec![var(b, 0), number(bits(8, 0)), boolean(Op::Eq, &[0, 1])],
        ModAtom {
            expr: E(0),
            source_width: w(8),
            matrix_width: w(8),
            resize: ResizeRule::Exact,
        },
        vec![],
        bits(8, 1),
        bits(8, 0),
        0,
    );
    let Contradiction::Modular { system, lambda, .. } = &mut linear(&mut c).contradiction else {
        panic!()
    };
    let row = system.rows[0].clone();
    system.rows.push(row);
    lambda.push(bits(8, 1));
    let mut budget = CheckerBudget::new(limits);
    assert_eq!(
        JudgmentChecker::check(&c, &mut budget)
            .expect_err("modular row cap")
            .kind,
        ErrorKind::BudgetExceeded
    );
}

#[test]
fn gf_boolean_rows_require_literal_polarity() {
    let mut positive = gf(input(0, 0), 1, true);
    positive.rule = Gf2Rule::Boolean { positive: true };
    let mut negative = gf(input(1, 0), 1, false);
    negative.rule = Gf2Rule::Boolean { positive: false };
    let system = Gf2System {
        round: 1,
        columns: vec![bit(0, 0)],
        rows: vec![positive, negative],
    };
    let mut c = cert(
        &[Sort::Bool],
        vec![
            var(Sort::Bool, 0),
            boolean(Op::Not, &[0]),
            boolean(Op::And, &[0, 1]),
        ],
        Judgment::Refutation { formula: E(2) },
        Rule::Algebraic(Algebraic {
            exchanges: vec![],
            contradiction: Contradiction::Gf2 {
                system,
                lambda: vec![3],
            },
        }),
    );
    accept(&c);
    let Contradiction::Gf2 { system, .. } = &mut linear(&mut c).contradiction else {
        panic!()
    };
    system.rows[1].rule = Gf2Rule::Boolean { positive: true };
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn wire_rejects_bad_packed_padding_dimensions_and_impossible_nested_counts() {
    let mut c = pinned();
    let raw = wire::encode(&c).expect("wire");
    let split = raw.len() - 9; // final two-bit lambda
    for tail in [&[0xff, 0xff, 0xff, 0xff, 15][..], &[3][..]] {
        let mut mutant = raw.clone();
        mutant[split..split + tail.len()].copy_from_slice(tail);
        assert_eq!(
            wire::decode(&mutant, &mut CheckerBudget::new(CheckerLimits::default()))
                .expect_err("dimension")
                .kind,
            ErrorKind::Malformed
        );
    }
    let Contradiction::Gf2 { lambda, .. } = &mut linear(&mut c).contradiction else {
        panic!()
    };
    lambda[0] |= 1 << 63;
    reject(&c, ErrorKind::Malformed);
    let mut over = raw;
    let mut section = 16;
    for _ in 0..3 {
        let size = u32::from_le_bytes(over[section..section + 4].try_into().expect("length"));
        section += 4 + size as usize;
    }
    // section length, count, id, Refutation, formula, Algebraic, exchange count
    over[section + 9..section + 14].copy_from_slice(&[0xff, 0xff, 0xff, 0xff, 15]);
    assert_eq!(
        wire::decode(&over, &mut CheckerBudget::new(CheckerLimits::default()))
            .expect_err("huge exchange count")
            .kind,
        ErrorKind::Malformed
    );
}

fn modular(
    nodes: Vec<Expr>,
    col: ModAtom,
    steps: Vec<ModStep>,
    coefficient: Bits,
    rhs: Bits,
    valuation: u16,
) -> Certificate {
    let source = nodes[0].sort;
    let width = col.matrix_width.get();
    let formula = E(nodes.len() as u32 - 1);
    let row = ModRow {
        origin: input(formula.0, 0),
        steps,
        coefficients: vec![coefficient],
        rhs,
    };
    let system = ModSystem {
        round: 1,
        width: w(width),
        columns: vec![col],
        rows: vec![row],
    };
    cert(
        &[source],
        nodes,
        Judgment::Refutation { formula },
        Rule::Algebraic(Algebraic {
            exchanges: vec![],
            contradiction: Contradiction::Modular {
                system,
                lambda: vec![bits(width, 1)],
                valuation,
            },
        }),
    )
}

#[test]
fn nonunit_131_bit_obstruction_needs_the_exact_valuation() {
    let b = bv(131);
    let a = power(131, 65);
    let rhs = power(131, 64);
    let nodes = vec![
        var(b, 0),
        number(a.clone()),
        expr(b, Op::Mul, &[0, 1]),
        number(rhs.clone()),
        boolean(Op::Eq, &[2, 3]),
    ];
    let steps = vec![
        step(2, bits(131, 1)),
        step(0, a.clone()),
        step(3, ones(131)),
    ];
    let c = modular(
        nodes,
        column(0, 131, 131, ResizeRule::Exact),
        steps,
        a,
        rhs,
        65,
    );
    accept(&c);
    for i in 0..7 {
        let mut mutant = c.clone();
        let Contradiction::Modular {
            system,
            lambda,
            valuation,
        } = &mut linear(&mut mutant).contradiction
        else {
            panic!()
        };
        match i {
            0 => *valuation = 64,
            1 => *valuation = 66,
            2 => system.columns[0].resize = ResizeRule::LowBits,
            3 => system.rows[0].steps[1].scale = power(131, 66),
            4 => system.rows[0].steps.push(step(3, ones(131))),
            5 => lambda[0] = bits(131, 0),
            _ => {
                system.rows[0].steps.pop();
            }
        }
        reject(&mutant, ErrorKind::InvalidRule);
    }
}

#[test]
fn canceled_low_slice_only_requires_a_matrix_width_source_step() {
    // (lo5(x) + y) - lo5(x) = y + 1 gives 0 = 1, no surviving columns.
    let b = bv(5);
    for source in [7, 5] {
        let nodes = vec![
            var(bv(source), 0),
            var(b, 1),
            expr(b, Op::Extract { high: 4, low: 0 }, &[0]),
            expr(b, Op::Add, &[2, 1]),
            expr(b, Op::Sub, &[3, 2]),
            number(bits(5, 1)),
            expr(b, Op::Add, &[1, 5]),
            boolean(Op::Eq, &[4, 6]),
        ];
        let row = ModRow {
            origin: input(7, 0),
            steps: vec![
                step(6, ones(5)),
                step(5, ones(5)),
                step(4, bits(5, 1)),
                step(3, bits(5, 1)),
                step(2, bits(5, 0)),
                step(1, bits(5, 0)),
            ],
            coefficients: vec![],
            rhs: bits(5, 1),
        };
        let system = ModSystem {
            round: 1,
            width: w(5),
            columns: vec![],
            rows: vec![row],
        };
        let mut c = cert(
            &[bv(source), b],
            nodes,
            Judgment::Refutation { formula: E(7) },
            Rule::Algebraic(Algebraic {
                exchanges: vec![],
                contradiction: Contradiction::Modular {
                    system,
                    lambda: vec![bits(5, 1)],
                    valuation: 5,
                },
            }),
        );
        if source == 5 {
            reject(&c, ErrorKind::InvalidRule);
            let Contradiction::Modular { system, .. } = &mut linear(&mut c).contradiction else {
                panic!()
            };
            system.rows[0].steps.push(step(0, bits(5, 0)));
        }
        accept(&c);
    }
}

#[test]
fn low_bits_and_scaled_narrow_wrap_are_checked_not_assumed() {
    let b = bv(5);
    let one = bits(5, 1);
    let two = bits(5, 2);
    let nodes = vec![
        var(bv(7), 0),
        expr(b, Op::Extract { high: 4, low: 0 }, &[0]),
        expr(b, Op::Add, &[1, 1]),
        number(one.clone()),
        boolean(Op::Eq, &[2, 3]),
    ];
    let steps = vec![
        step(2, one.clone()),
        step(1, two.clone()),
        step(0, two.clone()),
        step(3, ones(5)),
    ];
    accept(&modular(
        nodes,
        column(0, 7, 5, ResizeRule::LowBits),
        steps,
        two,
        one.clone(),
        1,
    ));
    let nodes = vec![
        var(bv(3), 0),
        expr(bv(3), Op::Add, &[0, 0]),
        number(bits(2, 0)),
        expr(b, Op::Concat, &[1, 2]),
        number(bits(5, 4)),
        boolean(Op::Eq, &[3, 4]),
    ];
    let steps = vec![
        step(3, one.clone()),
        step(1, bits(5, 4)),
        step(0, bits(5, 8)),
        step(4, ones(5)),
    ];
    accept(&modular(
        nodes,
        column(0, 3, 5, ResizeRule::ZeroExtend),
        steps,
        bits(5, 8),
        bits(5, 4),
        3,
    ));

    // SAT for x=4: 2*zext(x) - zext(x+x) = 8. Illegally distributing
    // through the second addition gives the spurious contradiction 0=8.
    let nodes = vec![
        var(bv(3), 0),
        expr(bv(3), Op::Add, &[0, 0]),
        expr(b, Op::ZeroExtend(2), &[1]),
        expr(b, Op::ZeroExtend(2), &[0]),
        expr(b, Op::Add, &[3, 3]),
        expr(b, Op::Sub, &[4, 2]),
        number(bits(5, 8)),
        boolean(Op::Eq, &[5, 6]),
    ];
    let steps = vec![
        step(5, one.clone()),
        step(4, one),
        step(2, ones(5)),
        step(3, bits(5, 2)),
        step(1, ones(5)),
        step(0, bits(5, 0)),
        step(6, ones(5)),
    ];
    let forged = modular(
        nodes,
        column(0, 3, 5, ResizeRule::ZeroExtend),
        steps,
        bits(5, 0),
        bits(5, 8),
        5,
    );
    reject(&forged, ErrorKind::InvalidRule);
}

// 2*x=2 -> x[1:0]=1; x XOR y=0 -> y[1:0]=1; 2*y=4 contradicts it.
fn chain() -> Certificate {
    let b = bv(3);
    let k = |v| bits(3, v);
    let nodes = vec![
        var(b, 0),
        var(b, 1),
        expr(b, Op::Add, &[0, 0]),
        number(k(2)),
        boolean(Op::Eq, &[2, 3]),
        expr(b, Op::BvXor, &[0, 1]),
        number(k(0)),
        boolean(Op::Eq, &[5, 6]),
        expr(b, Op::Add, &[1, 1]),
        number(k(4)),
        boolean(Op::Eq, &[8, 9]),
        boolean(Op::And, &[4, 7]),
        boolean(Op::And, &[11, 10]),
    ];
    let mod_row = |eq, sum, x, value, rhs| ModRow {
        origin: input(eq, 0),
        steps: vec![step(sum, k(1)), step(x, k(2)), step(value, k(7))],
        coefficients: vec![k(2)],
        rhs: k(rhs),
    };
    let mod_system = |round, x, rows| ModSystem {
        round,
        width: w(3),
        columns: vec![column(x, 3, 3, ResizeRule::Exact)],
        rows,
    };
    let first = ProvenExchange {
        fact: WordFact::Constant {
            term: E(0),
            value: bits(2, 1),
        },
        dependencies: vec![],
        derivation: Derivation::Modular {
            system: mod_system(1, 0, vec![mod_row(4, 2, 0, 3, 2)]),
            lambda: vec![k(1)],
        },
    };
    let gf_system = Gf2System {
        round: 2,
        columns: vec![bit(0, 0), bit(0, 1), bit(1, 0), bit(1, 1)],
        rows: vec![
            gf(input(7, 0), 5, false),
            gf(input(7, 1), 10, false),
            gf(imported(0, 0), 1, true),
            gf(imported(0, 1), 2, false),
        ],
    };
    let second = ProvenExchange {
        fact: WordFact::Constant {
            term: E(1),
            value: bits(2, 1),
        },
        dependencies: vec![0],
        derivation: Derivation::Gf2 {
            system: gf_system,
            width: w(3),
            lambdas: vec![vec![5], vec![10]],
        },
    };
    let last = ModRow {
        origin: imported(1, 0),
        steps: vec![],
        coefficients: vec![k(2)],
        rhs: k(2),
    };
    let system = mod_system(3, 1, vec![mod_row(10, 8, 1, 9, 4), last]);
    let contradiction = Contradiction::Modular {
        system,
        lambda: vec![k(1), k(7)],
        valuation: 3,
    };
    cert(
        &[b, b],
        nodes,
        Judgment::Refutation { formula: E(12) },
        Rule::Algebraic(Algebraic {
            exchanges: vec![first, second],
            contradiction,
        }),
    )
}

#[test]
fn both_exchange_directions_require_exact_bits_columns_dependencies_and_prior_rounds() {
    let c = chain();
    accept(&c);
    for i in 0..12 {
        let mut mutant = c.clone();
        let p = linear(&mut mutant);
        let Derivation::Gf2 {
            system,
            width,
            lambdas,
        } = &mut p.exchanges[1].derivation
        else {
            panic!()
        };
        let Contradiction::Modular { system: end, .. } = &mut p.contradiction else {
            panic!()
        };
        let mut kind = ErrorKind::InvalidRule;
        match i {
            0 => system.round = 1,
            1 => {
                system.rows[2].origin = imported(1, 0);
                kind = ErrorKind::Malformed;
            }
            2 => system.rows[2].origin = imported(0, 2),
            3 => {
                p.exchanges[0].fact = WordFact::Constant {
                    term: E(0),
                    value: bits(3, 1),
                }
            }
            4 => {
                p.exchanges[1].fact = WordFact::Equal {
                    left: E(1),
                    right: E(1),
                    bits: w(2),
                }
            }
            5 => {
                lambdas.pop();
                kind = ErrorKind::Malformed;
            }
            6 => lambdas[0][0] ^= 1,
            7 => p.exchanges[1].dependencies.clear(),
            8 => *width = w(4),
            9 => end.rows[1].origin = imported(0, 0),
            10 => end.round = 2,
            _ => end.columns[0].expr = E(0),
        }
        reject(&mutant, kind);
    }
}
