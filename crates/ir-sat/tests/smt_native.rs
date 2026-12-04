//! The SMT-LIB2 translation-validation fixtures of `ir-core/tests/smt.rs`, solved
//! offline by `sat-smt` (the ignored tests there run the same cases through `z3`).
use ir_core::MemoryContract;
use ir_sat::smtlib::{Answer, solve};

#[path = "../../ir-core/tests/common/smt_cases.rs"]
#[allow(dead_code)]
mod cases;

fn check(queries: &[(String, &str)]) {
    for (i, (smt, want)) in queries.iter().enumerate() {
        let answers = solve(smt).unwrap_or_else(|e| panic!("query {i}: {e}\n{smt}"));
        let [answer] = answers.as_slice() else { panic!("query {i}: one check-sat expected, got {answers:?}") };
        assert_eq!(answer.word(), *want, "query {i}: {answer:?}\n{smt}");
    }
}

#[test]
fn dynamic_branches_host_responses_and_typed_exits() {
    check(&cases::queries(MemoryContract::Normal, &cases::dynamic_branch_cases()));
}

#[test]
fn input_events_and_precise_input_faults() {
    let (normal, precise) = cases::input_event_cases();
    check(&cases::queries(MemoryContract::Normal, &normal));
    check(&cases::queries(MemoryContract::PreciseFaults, &precise));
}

#[test]
fn bitvectors_at_arithmetic_and_vector_boundaries() {
    let queries = cases::queries(MemoryContract::Normal, &cases::boundary_cases());
    check(&queries);
    // The constant miter folds or evaluates without search: no counterexample input exists.
    let answers = solve(&queries[0].0).expect("solves");
    assert!(matches!(answers[..], [Answer::Unsat(_)]), "{answers:?}");
}
