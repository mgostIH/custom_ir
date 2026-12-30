//! Cross-implementation V1 raw-DAG vectors, frozen independently by sat-smt.
use super::*;
use crate::{CheckerLimits, DeclId, Declaration, Expr, Ownership, Section};
use std::num::NonZeroU16;

fn node(sort: Sort, op: Op, args: &[u32]) -> Expr {
    Expr {
        sort,
        op,
        args: args.iter().copied().map(ExprId).collect(),
    }
}

fn digest(cnf: &CanonicalCnf) -> String {
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let at = ErrorLocation::new(Section::Proofs);
    let bytes = crate::slr1::identity(cnf, &mut budget, at).expect("DIMACS");
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn encode_frame(nodes: &[Expr], sort: Sort, roots: &[u32]) -> CanonicalCnf {
    let decls = ["a", "b"].map(|name| Declaration {
        name: name.into(),
        sort,
        ownership: Ownership::ImmutableFormal,
    });
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let dag = TypedDag::check(&decls, nodes, &mut budget).expect("DAG");
    let ids: Vec<_> = roots.iter().copied().map(ExprId).collect();
    RootFrame {
        assertions: &ids[..2],
        assumptions: &ids[2..],
    }
    .encode(&dag, &mut budget, ErrorLocation::new(Section::Expressions))
    .expect("CNF")
}

#[test]
fn ordered_roots_preserve_conjunction_duplicates_and_constants() {
    let b = Sort::Bool;
    let nodes = [
        node(b, Op::Var(DeclId(0)), &[]),
        node(b, Op::Var(DeclId(1)), &[]),
        node(b, Op::Var(DeclId(0)), &[]),
        node(b, Op::And, &[0, 1]),
        node(b, Op::Not, &[2]),
        node(b, Op::Bool(true), &[]),
        node(b, Op::Bool(false), &[]),
        node(b, Op::And, &[3, 4, 3, 5, 6]),
    ];
    let expected = "206bd92ee55ba4ec001b7c32d386afdcfa1d6966356b4f9f70f7c90806aa5bb2";
    let cnf = encode_frame(&nodes, b, &[3, 4, 3, 5, 6]);
    assert_eq!((cnf.num_vars, cnf.clauses.len()), (4, 9));
    assert_eq!(digest(&cnf), expected);
    for wrong in [&[3, 4, 5, 6][..], &[3, 4, 3, 6, 5], &[0, 1, 4, 3, 5, 6]] {
        assert_ne!(digest(&encode_frame(&nodes, b, wrong)), expected);
    }
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let decls = ["a", "b"].map(|name| Declaration {
        name: name.into(),
        sort: b,
        ownership: Ownership::ImmutableFormal,
    });
    let dag = TypedDag::check(&decls, &nodes, &mut budget).expect("dag");
    let at = ErrorLocation::new(Section::Proofs);
    assert_eq!(
        RootFrame::formula(&dag, &ExprId(7), true, at)
            .expect("frame")
            .encode(&dag, &mut budget, at)
            .expect("outer"),
        cnf
    );
    assert_ne!(
        encode_symbolic_roots(&dag, &[ExprId(7)], &mut budget, at).expect("gate"),
        cnf
    );
}

#[test]
fn reversed_comparisons_have_independent_strict_gates() {
    let b = Sort::Bool;
    let v = Sort::Bv(NonZeroU16::new(2).expect("two"));
    let w = Sort::Bv(NonZeroU16::new(3).expect("three"));
    let mut nodes = [
        node(v, Op::Var(DeclId(0)), &[]),
        node(v, Op::Var(DeclId(1)), &[]),
        node(v, Op::Var(DeclId(1)), &[]),
        node(b, Op::Ule, &[0, 1]),
        node(b, Op::Ult, &[2, 0]),
        node(b, Op::Sle, &[0, 1]),
        node(w, Op::ZeroExtend(1), &[0]),
        node(v, Op::Extract { high: 1, low: 0 }, &[1]),
        node(w, Op::SignExtend(1), &[7]),
        node(b, Op::Eq, &[6, 8]),
    ];
    let roots = [3, 4, 5, 9, 3];
    let expected = "f6ebf6a31f5e2d1d60013e9aa74278b7ba821aa72eb255158b30c7e493eb6f97";
    let cnf = encode_frame(&nodes, v, &roots);
    assert_eq!((cnf.num_vars, cnf.clauses.len()), (21, 68));
    assert_eq!(&cnf.clauses[63..], &[[-9], [13], [-17], [21], [-9]]);
    assert_eq!(digest(&cnf), expected);
    for idx in [3, 5] {
        nodes[idx].args.reverse();
        assert_ne!(digest(&encode_frame(&nodes, v, &roots)), expected);
        nodes[idx].args.reverse();
    }
}
