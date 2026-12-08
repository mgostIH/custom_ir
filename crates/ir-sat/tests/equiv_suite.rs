//! The 19 translation-validation cases of `ir-passes/examples/equiv_suite`, proved or
//! refuted offline by `sat-smt` (`tools/verify_equiv.py` runs the same queries in Z3).
//! Expectations are fixed here, independent of the emitter, including the SAT controls.
#[path = "../../ir-passes/examples/equiv_suite/cases.rs"]
mod cases;

const EXPECTED: [(&str, &str); 19] = [
    ("arm-single", "unsat"),
    ("thumb-single", "unsat"),
    ("arm-diamond", "unsat"),
    ("thumb-diamond", "unsat"),
    ("branch-state", "sat"),
    ("dereference-address", "sat"),
    ("dereference-state", "sat"),
    ("host-state", "unsat"),
    ("host-delayed-write", "sat"),
    ("host-stale-read", "sat"),
    ("mem-normal", "unsat"),
    ("mem-precise", "unsat"),
    ("mem-missing-fault-snapshot", "sat"),
    ("call-suspension", "unsat"),
    ("call-clobber", "sat"),
    ("trap-sink", "unsat"),
    ("trap-sink-ignored-hot-use", "sat"),
    ("canonical-shared", "unsat"),
    ("self-borrow-in", "sat"),
];

#[test]
fn every_translation_validation_case_is_decided_offline() -> Result<(), String> {
    let queries = cases::all()?;
    let names: Vec<&str> = queries.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, EXPECTED.map(|(name, _)| name), "case list");
    for ((name, query), (_, want)) in queries.iter().zip(EXPECTED) {
        let answers = ir_sat::smtlib::solve(query)?;
        let words: Vec<&str> = answers.iter().map(|a| a.word()).collect();
        assert_eq!(words, [want], "{name}: {answers:?}");
    }
    Ok(())
}
