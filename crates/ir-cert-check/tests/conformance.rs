//! Mathematical fixtures. No producer, solver, simplifier, or shared cache.
use std::num::NonZeroU16;

use ir_cert_check::{
    Certificate, CheckError, CheckerBudget, CheckerLimits, ContextId as C, ContextNode as Scope,
    DeclId as D, Declaration, ErrorKind, ExpectedProblem, Expr, ExprId as E, Judgment as J,
    JudgmentChecker, Op, Ownership, ProofId as P, ProofNode, Rule as R, Section, Sort, verify,
    wire,
};

fn width(w: u16) -> NonZeroU16 {
    NonZeroU16::new(w).expect("fixture width")
}
fn bv(w: u16) -> Sort {
    Sort::Bv(width(w))
}
fn decl(name: &str, sort: Sort, ownership: Ownership) -> Declaration {
    Declaration {
        name: name.into(),
        sort,
        ownership,
    }
}
fn expr(sort: Sort, op: Op, args: &[u32]) -> Expr {
    Expr {
        sort,
        op,
        args: args.iter().copied().map(E).collect(),
    }
}
fn var(sort: Sort, d: u32) -> Expr {
    expr(sort, Op::Var(D(d)), &[])
}
fn bool_expr(op: Op, args: &[u32]) -> Expr {
    expr(Sort::Bool, op, args)
}
fn assume(parent: u32, p: u32) -> Scope {
    Scope::Assume {
        parent: C(parent),
        proposition: E(p),
    }
}
fn eq(ctx: u32, lhs: u32, rhs: u32) -> J {
    J::TermEq {
        ctx: C(ctx),
        lhs: E(lhs),
        rhs: E(rhs),
    }
}
fn step(conclusion: J, rule: R) -> ProofNode {
    ProofNode { conclusion, rule }
}
fn expected<'a>(c: &'a Certificate, conclusion: &'a J) -> ExpectedProblem<'a> {
    ExpectedProblem {
        declarations: &c.declarations,
        expressions: &c.expressions,
        contexts: &c.contexts,
        conclusion,
    }
}
fn accept(c: &Certificate, goal: J) {
    let bytes = wire::encode(c).expect("encode fixture");
    let problem = expected(c, &goal);
    let checked = verify(&problem, &bytes, CheckerLimits::default()).expect("valid derivation");
    assert!(std::ptr::eq(checked.problem(), &problem));
    assert_eq!(checked.conclusion(), &goal);
}
fn reject(c: &Certificate, kind: ErrorKind) -> CheckError {
    let bytes = wire::encode(c).expect("encode invalid derivation");
    let goal = &c.proofs.last().expect("fixture root").conclusion;
    let err = verify(&expected(c, goal), &bytes, CheckerLimits::default())
        .expect_err("invalid proof accepted");
    assert_eq!(err.kind, kind, "{err}");
    err
}

fn transitivity() -> Certificate {
    let s = bv(8);
    Certificate {
        // Equal display names must not alias distinct symbols.
        declarations: vec![decl("n", s, Ownership::ImmutableFormal); 3],
        expressions: vec![
            var(s, 0),
            var(s, 1),
            var(s, 2),
            bool_expr(Op::Eq, &[0, 1]),
            bool_expr(Op::Eq, &[1, 2]),
        ],
        contexts: vec![Scope::Root, assume(0, 3), assume(1, 4)],
        proofs: vec![
            step(eq(1, 0, 1), R::Assumption(C(1))),
            step(eq(2, 1, 2), R::Assumption(C(2))),
            step(eq(2, 0, 2), R::Trans(P(0), P(1))),
        ],
    }
}

#[test]
fn transitivity_weakening_symmetry_and_congruence() {
    let mut c = transitivity();
    accept(&c, eq(2, 0, 2));
    c.expressions
        .extend([expr(bv(8), Op::Add, &[2, 1]), expr(bv(8), Op::Add, &[0, 1])]);
    c.proofs.extend([
        step(eq(2, 2, 0), R::Sym(P(2))),
        step(eq(2, 1, 1), R::Refl),
        step(eq(2, 5, 6), R::Congruence(vec![P(3), P(4)])),
    ]);
    accept(&c, eq(2, 5, 6));
    c.expressions[6].op = Op::Sub;
    assert_eq!(reject(&c, ErrorKind::InvalidRule).location.step, Some(5));

    let mut c = transitivity();
    c.proofs.push(step(eq(2, 0, 1), R::Weaken(P(0))));
    accept(&c, eq(2, 0, 1));
    c.proofs[0].rule = R::Refl;
    assert_eq!(reject(&c, ErrorKind::InvalidRule).location.step, Some(0));
}

#[test]
fn external_statement_binds_syntax_ownership_context_and_goal() {
    let c = transitivity();
    let goal = eq(2, 0, 2);
    let bytes = wire::encode(&c).expect("encode");
    let mismatched = |expectation: ExpectedProblem<'_>| {
        let error =
            verify(&expectation, &bytes, CheckerLimits::default()).expect_err("different theorem");
        assert_eq!(error.kind, ErrorKind::ExpectedMismatch);
        assert_eq!(error.location.section, Section::Statement);
    };
    mismatched(expected(&c, &eq(2, 0, 0)));
    let mut other = c.clone();
    other.expressions[3].args.swap(0, 1);
    mismatched(expected(&other, &goal));
    other = c.clone();
    other.declarations[0].ownership = Ownership::Mutable;
    mismatched(expected(&other, &goal));
    other = c.clone();
    other.contexts[2] = assume(0, 4);
    mismatched(expected(&other, &goal));
}

fn array_branches() -> Certificate {
    let arr = Sort::Array {
        index: width(8),
        value: width(32),
    };
    let formal = Ownership::ImmutableFormal;
    Certificate {
        declarations: vec![
            decl("A", arr, Ownership::Mutable),
            decl("i", bv(8), formal),
            decl("j", bv(8), formal),
            decl("v", bv(32), formal),
        ],
        expressions: vec![
            var(arr, 0),
            var(bv(8), 1),
            var(bv(8), 2),
            var(bv(32), 3),
            bool_expr(Op::Eq, &[1, 2]),
            bool_expr(Op::Not, &[4]),
            expr(arr, Op::Store, &[0, 1, 3]),
            expr(bv(32), Op::Select, &[6, 2]),
            expr(bv(32), Op::Select, &[0, 2]),
            bool_expr(Op::Bool(true), &[]),
        ],
        contexts: vec![Scope::Root, assume(0, 4), assume(0, 5)],
        proofs: vec![
            step(eq(1, 1, 2), R::Assumption(C(1))),
            step(eq(1, 7, 3), R::ReadOverWrite(P(0))),
            step(eq(2, 5, 9), R::Assumption(C(2))),
            step(eq(2, 7, 8), R::ReadOverWrite(P(2))),
        ],
    }
}

#[test]
fn contextual_read_over_write_hit_and_miss_share_one_raw_read() {
    let mut c = array_branches();
    accept(&c, eq(2, 7, 8));
    c.proofs[3].conclusion = eq(2, 7, 3);
    reject(&c, ErrorKind::InvalidRule);
    c.proofs.truncate(2);
    accept(&c, eq(1, 7, 3));
    c.proofs[0].conclusion = eq(1, 4, 9); // (i = j) = true
    accept(&c, eq(1, 7, 3));
    c.proofs[1].conclusion = eq(1, 7, 8);
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn sibling_branch_cannot_supply_a_fact_or_a_read_premise() {
    let mut c = array_branches();
    c.proofs[3] = step(eq(2, 7, 3), R::ReadOverWrite(P(0)));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[3].rule = R::Weaken(P(1));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[3] = step(eq(2, 1, 2), R::Assumption(C(1)));
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn ill_sorted_widths_arrays_extracts_and_overflow_are_malformed() {
    let mut c = array_branches();
    c.expressions[7].sort = bv(16);
    reject(&c, ErrorKind::Malformed);
    c = array_branches();
    c.expressions[6].args[2] = E(1);
    reject(&c, ErrorKind::Malformed);
    c = transitivity();
    c.expressions
        .push(expr(bv(9), Op::Extract { high: 8, low: 0 }, &[0]));
    reject(&c, ErrorKind::Malformed);
    c.expressions[5] = expr(bv(8), Op::ZeroExtend(u16::MAX), &[0]);
    reject(&c, ErrorKind::Malformed);
    c.declarations
        .push(decl("wide", bv(u16::MAX), Ownership::ImmutableFormal));
    c.expressions[5] = var(bv(u16::MAX), 3);
    c.expressions.push(expr(bv(7), Op::Concat, &[5, 0]));
    reject(&c, ErrorKind::Malformed);
}

#[test]
fn forward_self_and_cyclic_references_are_rejected() {
    let c = transitivity();
    let mut wrong = c.clone();
    wrong.expressions[3].args[0] = E(4);
    reject(&wrong, ErrorKind::Malformed);
    wrong = c.clone();
    wrong.contexts[1] = assume(2, 3);
    reject(&wrong, ErrorKind::Malformed);
    for id in [0, 1] {
        wrong = c.clone();
        wrong.proofs[0].rule = R::Sym(P(id));
        reject(&wrong, ErrorKind::Malformed);
    }
    wrong = c;
    wrong.contexts[1] = Scope::Derived {
        parent: C(0),
        proposition: E(3),
        proof: P(0),
    };
    reject(&wrong, ErrorKind::InvalidRule);
}

#[test]
fn derived_extensions_require_an_earlier_parent_proof() {
    let mut c = transitivity();
    c.contexts.push(Scope::Derived {
        parent: C(2),
        proposition: E(3),
        proof: P(0),
    });
    c.proofs.push(step(eq(3, 0, 1), R::Assumption(C(3))));
    accept(&c, eq(3, 0, 1));
    c.contexts[3] = Scope::Derived {
        parent: C(2),
        proposition: E(3),
        proof: P(4),
    };
    c.proofs.push(step(eq(2, 0, 1), R::Weaken(P(0))));
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn substitution_is_simultaneous_and_preserves_immutable_ownership() {
    let s = bv(8);
    let inst = |pairs: &[(u32, u32)]| R::Instantiate {
        proof: P(0),
        bindings: pairs.iter().map(|&(d, e)| (D(d), E(e))).collect(),
    };
    let mut c = Certificate {
        declarations: vec![
            decl("x", s, Ownership::ImmutableFormal),
            decl("y", s, Ownership::ImmutableFormal),
            decl("m", s, Ownership::Mutable),
        ],
        expressions: vec![
            var(s, 0),
            var(s, 1),
            var(s, 2),
            expr(s, Op::Sub, &[0, 1]),
            expr(s, Op::Sub, &[1, 0]),
            expr(s, Op::Sub, &[1, 1]),
            expr(s, Op::Sub, &[2, 1]),
            expr(s, Op::Add, &[1, 2]),
            expr(s, Op::Sub, &[7, 1]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![
            step(eq(0, 3, 3), R::Refl),
            step(eq(0, 4, 4), inst(&[(0, 1), (1, 0)])),
        ],
    };
    accept(&c, eq(0, 4, 4));
    c.proofs[1].conclusion = eq(0, 5, 5);
    reject(&c, ErrorKind::InvalidRule);
    for (image, target) in [(2, 6), (7, 8)] {
        c.proofs[1] = step(eq(0, target, target), inst(&[(0, image)]));
        reject(&c, ErrorKind::InvalidRule);
    }
    c.proofs[1] = step(eq(0, 5, 5), inst(&[(0, 1), (0, 1)]));
    reject(&c, ErrorKind::Malformed);
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let err = JudgmentChecker::check(&c, &mut budget).expect_err("duplicate direct binding");
    assert_eq!(err.kind, ErrorKind::InvalidRule);
    assert_eq!(err.location.step, Some(1));
}

fn implications() -> Certificate {
    Certificate {
        declarations: vec![
            decl("p", Sort::Bool, Ownership::ImmutableFormal),
            decl("q", Sort::Bool, Ownership::ImmutableFormal),
        ],
        expressions: vec![
            var(Sort::Bool, 0),
            var(Sort::Bool, 1),
            bool_expr(Op::And, &[0, 1]),
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::Not, &[2]),
        ],
        contexts: vec![Scope::Root, assume(0, 2), assume(0, 4)],
        proofs: vec![
            step(eq(1, 2, 3), R::Assumption(C(1))),
            step(eq(1, 0, 3), R::AndElim(P(0))),
            step(
                J::Implies {
                    ctx: C(0),
                    premise: E(2),
                    conclusion: E(0),
                },
                R::ImpIntro(P(1)),
            ),
            step(eq(1, 0, 3), R::ImpElim(P(2), P(0))),
            step(
                J::CondEq {
                    ctx: C(0),
                    guard: E(2),
                    lhs: E(0),
                    rhs: E(3),
                },
                R::CondIntro(P(1)),
            ),
            step(eq(1, 0, 3), R::CondElim(P(4), P(0))),
        ],
    }
}

#[test]
fn implication_direction_and_guard_discharge_are_mandatory() {
    let mut c = implications();
    accept(&c, eq(1, 0, 3));
    c.proofs.truncate(3);
    c.proofs[2].conclusion = J::Implies {
        ctx: C(0),
        premise: E(0),
        conclusion: E(2),
    };
    assert_eq!(reject(&c, ErrorKind::InvalidRule).location.step, Some(2));
    c = implications();
    c.proofs[3] = step(eq(1, 2, 3), R::ImpElim(P(2), P(1)));
    reject(&c, ErrorKind::InvalidRule);
    c = implications();
    c.proofs[5] = step(eq(0, 3, 0), R::Sym(P(4)));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[5] = step(eq(1, 0, 3), R::CondElim(P(4), P(1)));
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn case_split_discharges_only_complementary_direct_children() {
    let mut c = implications();
    c.proofs.extend([
        step(eq(1, 1, 3), R::AndElim(P(0))),
        step(eq(1, 2, 3), R::AndIntro(P(1), P(6))),
        step(eq(1, 0, 0), R::Refl),
        step(eq(2, 0, 0), R::Refl),
        step(eq(0, 0, 0), R::Cases(P(8), P(9))),
    ]);
    accept(&c, eq(0, 0, 0));
    c.contexts[2] = assume(0, 1);
    reject(&c, ErrorKind::InvalidRule);
    c.contexts[2] = assume(1, 4);
    reject(&c, ErrorKind::InvalidRule);
}

fn witness() -> Certificate {
    Certificate {
        declarations: vec![
            decl("x", bv(8), Ownership::ImmutableFormal),
            decl("w", bv(8), Ownership::Witness),
        ],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),
            var(bv(8), 0),
            var(bv(8), 1),
            bool_expr(Op::Eq, &[2, 1]),
            bool_expr(Op::And, &[0, 3]),
        ],
        contexts: vec![
            Scope::Root,
            Scope::OpenWitness {
                parent: C(0),
                declaration: D(1),
                theorem: P(0),
            },
        ],
        proofs: vec![
            step(
                J::DefExt {
                    from: E(0),
                    to: E(4),
                    fresh: D(1),
                },
                R::Define,
            ),
            step(eq(1, 2, 1), R::Assumption(C(1))),
            step(eq(1, 1, 2), R::Sym(P(1))),
            step(eq(1, 1, 1), R::Trans(P(2), P(1))),
            step(eq(0, 1, 1), R::CloseWitness(P(3))),
        ],
    }
}

#[test]
fn witness_closes_only_over_a_witness_free_conclusion() {
    let mut c = witness();
    accept(&c, eq(0, 1, 1));
    c.proofs[4] = step(eq(0, 2, 1), R::CloseWitness(P(1)));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[4] = step(eq(0, 3, 3), R::Refl);
    reject(&c, ErrorKind::InvalidRule);
    c.proofs.pop();
    reject(&c, ErrorKind::InvalidRule);
    c = witness();
    c.contexts.push(Scope::OpenWitness {
        parent: C(0),
        declaration: D(1),
        theorem: P(0),
    });
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn local_bindings_do_not_leak_into_sibling_expressions() {
    let mut c = transitivity();
    c.declarations.push(decl("tmp", bv(8), Ownership::Local));
    c.expressions
        .extend([var(bv(8), 3), expr(bv(8), Op::Add, &[5, 0])]);
    c.contexts.push(Scope::Introduce {
        parent: C(0),
        declaration: D(3),
    });
    c.proofs.push(step(eq(3, 6, 6), R::Refl));
    accept(&c, eq(3, 6, 6));
    c.proofs[3].conclusion = eq(1, 6, 6);
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn definitions_require_fresh_acyclic_global_symbols() {
    let mut c = witness();
    c.declarations[1].ownership = Ownership::Auxiliary;
    c.contexts.truncate(1);
    c.proofs.truncate(1);
    let sat = J::SatPreserving {
        from: E(0),
        to: E(4),
    };
    c.proofs.push(step(sat.clone(), R::Reduce(P(0))));
    accept(&c, sat);
    c.expressions[3].args[1] = E(2);
    reject(&c, ErrorKind::InvalidRule);
    c.expressions[3].args[1] = E(1);
    c.expressions[4].args[0] = E(3);
    c.proofs[0].conclusion = J::DefExt {
        from: E(3),
        to: E(4),
        fresh: D(1),
    };
    c.proofs.truncate(1);
    reject(&c, ErrorKind::InvalidRule);
}

fn project(from: u32, to: u32) -> J {
    J::ProjExt {
        from: E(from),
        to: E(to),
        preserved: vec![D(0)],
    }
}
fn sat(from: u32, to: u32) -> J {
    J::SatPreserving {
        from: E(from),
        to: E(to),
    }
}
fn refute(formula: u32) -> J {
    J::Refutation {
        formula: E(formula),
    }
}
fn reductions() -> Certificate {
    Certificate {
        declarations: vec![decl("p", Sort::Bool, Ownership::ImmutableFormal)],
        expressions: vec![
            bool_expr(Op::Bool(false), &[]),
            var(Sort::Bool, 0),
            bool_expr(Op::And, &[0, 1]),
            bool_expr(Op::And, &[1, 2]),
            bool_expr(Op::Not, &[3]),
            bool_expr(Op::Not, &[2]),
            bool_expr(Op::Bool(true), &[]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![
            step(project(3, 2), R::Project),
            step(sat(3, 2), R::Reduce(P(0))),
            step(project(2, 0), R::Project),
            step(sat(2, 0), R::Reduce(P(2))),
            step(sat(3, 0), R::Compose(P(1), P(3))),
            step(refute(0), R::RefuteFalse),
            step(refute(3), R::Refute(P(4), P(5))),
        ],
    }
}

#[test]
fn reduction_composition_and_refutation_preserve_exact_direction() {
    let mut c = reductions();
    accept(&c, refute(3));
    c.proofs[6].conclusion = refute(2);
    reject(&c, ErrorKind::InvalidRule);
    c.proofs.truncate(5);
    c.proofs[4].rule = R::Compose(P(3), P(1));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs.truncate(2);
    c.proofs[1].conclusion = sat(2, 3);
    reject(&c, ErrorKind::InvalidRule);
    c.proofs.truncate(1);
    c.proofs[0].conclusion = project(2, 3);
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn satisfiability_is_not_congruence_under_negation() {
    let mut c = reductions();
    c.proofs.truncate(2);
    c.proofs.push(step(eq(0, 4, 5), R::Congruence(vec![P(1)])));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[2] = step(sat(4, 5), R::Reduce(P(0)));
    reject(&c, ErrorKind::InvalidRule);
    c.proofs[2] = step(sat(4, 5), R::Reduce(P(1)));
    reject(&c, ErrorKind::InvalidRule);
}

#[test]
fn a_satisfiable_intermediate_is_not_a_counterexample_to_the_bound_root() {
    let mut c = reductions();
    c.expressions.push(bool_expr(Op::And, &[0, 6])); // false && true
    c.proofs = vec![
        step(project(7, 6), R::Project),
        step(sat(7, 6), R::Reduce(P(0))),
        step(refute(6), R::RefuteFalse),
        step(refute(7), R::Refute(P(1), P(2))),
    ];
    assert_eq!(reject(&c, ErrorKind::InvalidRule).location.step, Some(2));

    c.proofs.truncate(3);
    assert_eq!(
        reject(&c, ErrorKind::MathematicallyFalse).location.step,
        Some(2)
    );
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let err = JudgmentChecker::check(&c, &mut budget).expect_err("unbound proof is invalid");
    assert_eq!(err.kind, ErrorKind::InvalidRule);
}

#[test]
fn earlier_contradiction_and_closed_counterexample_are_distinct() {
    let mut c = reductions();
    c.contexts.push(assume(0, 0));
    c.proofs = vec![
        step(eq(1, 0, 6), R::Assumption(C(1))),
        step(refute(0), R::Contradiction(P(0))),
    ];
    accept(&c, refute(0));
    c.proofs[1] = step(refute(6), R::RefuteFalse);
    reject(&c, ErrorKind::MathematicallyFalse);
}

#[test]
fn typed_dag_charges_nodes_and_each_repeated_operand() {
    let nodes = [
        bool_expr(Op::Bool(true), &[]),
        bool_expr(Op::And, &[0; 16]),
    ];
    let check = |count, max_work| {
        let mut budget = CheckerBudget::new(CheckerLimits {
            max_work,
            ..CheckerLimits::default()
        });
        ir_cert_check::TypedDag::check(&[], &nodes[..count], &mut budget)
            .map(|_| budget.work())
            .map_err(|e| e.kind)
    };
    assert_eq!(check(0, 0), Ok(0));
    assert_eq!(check(1, 0), Err(ErrorKind::BudgetExceeded));
    assert_eq!(check(2, 17), Err(ErrorKind::BudgetExceeded));
    assert_eq!(check(2, 18), Ok(18));
}

#[test]
fn nary_and_or_arity_soundness_budget_and_wire_roundtrip() {
    // P0: Congruence must reject mismatched arity: And(true, true) != And(true, true, false).
    let cong_bad = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),          // 0: true
            bool_expr(Op::Bool(false), &[]),         // 1: false
            bool_expr(Op::And, &[0, 0]),             // 2: And(true, true)
            bool_expr(Op::And, &[0, 0, 1]),          // 3: And(true, true, false)
        ],
        contexts: vec![Scope::Root],
        proofs: vec![
            step(eq(0, 0, 0), R::Refl),
            step(eq(0, 2, 3), R::Congruence(vec![P(0), P(0)])),
        ],
    };
    reject(&cong_bad, ErrorKind::InvalidRule);

    // P0: Instantiate must reject mismatched arity: And(true, true) = true /= And(true, true, false) = true.
    let inst_bad = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),          // 0: true
            bool_expr(Op::Bool(false), &[]),         // 1: false
            bool_expr(Op::And, &[0, 0]),             // 2: And(true, true)
            bool_expr(Op::And, &[0, 0, 1]),          // 3: And(true, true, false)
        ],
        contexts: vec![Scope::Root],
        proofs: vec![
            step(eq(0, 0, 0), R::Refl),
            step(eq(0, 2, 0), R::AndIntro(P(0), P(0))),
            step(
                eq(0, 3, 0),
                R::Instantiate {
                    proof: P(1),
                    bindings: vec![],
                },
            ),
        ],
    };
    reject(&inst_bad, ErrorKind::InvalidRule);

    // P1: Sort scratch buffer in TypedDag::check must be charged against max_allocated_bytes.
    let mut tiny_alloc = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: 4,
        ..CheckerLimits::default()
    });
    let err = ir_cert_check::TypedDag::check(
        &[],
        &[
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::And, &[0, 1, 2]),
        ],
        &mut tiny_alloc,
    )
    .err()
    .expect("sort scratch must hit allocation limit");
    assert_eq!(err.kind, ErrorKind::BudgetExceeded);

    // P1: Repeated n-ary instantiation charges every operand edge against max_work.
    let mut inst_work = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::And, &[0; 16]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![step(eq(0, 1, 1), R::Refl)],
    };
    for _ in 0..20 {
        inst_work.proofs.push(step(
            eq(0, 1, 1),
            R::Instantiate {
                proof: P(0),
                bindings: vec![],
            },
        ));
    }
    let mut tight_work = CheckerBudget::new(CheckerLimits {
        max_work: 200,
        ..CheckerLimits::default()
    });
    assert_eq!(
        JudgmentChecker::check(&inst_work, &mut tight_work)
            .expect_err("n-ary instantiate edge work must exhaust max_work")
            .kind,
        ErrorKind::BudgetExceeded
    );

    // P2: Binary And(0, 0) repeating the sole prior expression must round-trip.
    let repeat_bin = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::And, &[0, 0]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![step(eq(0, 1, 1), R::Refl)],
    };
    accept(&repeat_bin, eq(0, 1, 1));

    // P2: 4-input And Congruence must round-trip through wire.rs.
    let cong4 = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::And, &[0, 0, 0, 0]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![
            step(eq(0, 0, 0), R::Refl),
            step(eq(0, 1, 1), R::Congruence(vec![P(0), P(0), P(0), P(0)])),
        ],
    };
    accept(&cong4, eq(0, 1, 1));

    // P2: Invalid fixed arity (`Not(true, true, true, true)`) must return Malformed, not BudgetExceeded.
    let bad_not = Certificate {
        declarations: vec![],
        expressions: vec![
            bool_expr(Op::Bool(true), &[]),
            bool_expr(Op::Not, &[0, 0, 0, 0]),
        ],
        contexts: vec![Scope::Root],
        proofs: vec![step(eq(0, 0, 0), R::Refl)],
    };
    let mut b = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        JudgmentChecker::check(&bad_not, &mut b)
            .expect_err("fixed-arity Not(4) must be Malformed")
            .kind,
        ErrorKind::Malformed
    );
    let bad_not_bytes = wire::encode(&bad_not).expect("encode bad_not");
    let mut wb = CheckerBudget::new(CheckerLimits::default());
    assert_eq!(
        wire::decode(&bad_not_bytes, &mut wb)
            .expect_err("wire decode Not(4) must be Malformed")
            .kind,
        ErrorKind::Malformed
    );
}

#[test]
fn deep_raw_arena_and_context_chain_do_not_use_the_call_stack() {
    let mut c = Certificate {
        declarations: vec![],
        expressions: vec![bool_expr(Op::Bool(true), &[])],
        contexts: vec![Scope::Root],
        proofs: vec![],
    };
    const DEPTH: u32 = 20_000;
    for i in 0..DEPTH {
        c.expressions.push(bool_expr(Op::Not, &[i]));
        c.contexts.push(assume(i, i));
    }
    c.proofs.push(step(eq(DEPTH, DEPTH, DEPTH), R::Refl));
    accept(&c, eq(DEPTH, DEPTH, DEPTH));
}
