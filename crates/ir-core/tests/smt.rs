use std::io::Write;
use std::process::{Command, Stdio};

use ir_core::MemoryContract;

#[path = "common/smt_cases.rs"]
mod cases;

use cases::{
    DIAMOND, HOST_DIAMOND, INPUT_SEQUENCE, SELECT, boundary_cases, dynamic_branch_cases, input_event_cases, ir,
    query, queries,
};
use ir_core::smt::{equivalence, equivalence_with_contract};

#[test]
fn emits_shared_inputs_and_side_local_typed_ssa() {
    let smt = query(DIAMOND, SELECT);
    assert!(smt.starts_with("(set-logic QF_BV)\n"));
    assert!(smt.ends_with("(check-sat)\n"));
    assert_eq!(smt.matches("(declare-fun input_0 ").count(), 1);
    assert!(smt.contains("(define-fun l_v0 () (_ BitVec 8) input_0)"));
    assert!(smt.contains("(define-fun r_v0 () (_ BitVec 8) input_0)"));
    assert!(smt.contains("(define-fun l_v2 () (_ BitVec 1) (ite (bvslt l_v0 l_v1) #b1 #b0))"));
    assert!(smt.contains("(define-fun r_v2 () (_ BitVec 8) (bvadd r_v0 r_v1))"));
    assert!(smt.contains("(ite (= r_v3 #b1) r_v2 r_v1)"));
    assert!(smt.contains("(= l_v2 #b1)"));
    assert!(smt.contains("(define-fun l_v6 () (_ BitVec 8) t_"));
    assert!(smt.contains("(assert "));
    assert_eq!(smt, query(DIAMOND, SELECT));
}

#[test]
fn lowers_host_responses_by_dynamic_ordinal_and_preserves_register_snapshots() {
    let smt = query(HOST_DIAMOND, HOST_DIAMOND);
    assert!(smt.starts_with("(set-logic QF_UFBV)\n"));
    assert_eq!(
        smt.matches("(declare-fun initial_reg_17 () (_ BitVec 8))")
            .count(),
        1
    );
    assert_eq!(
        smt.matches("(declare-fun host_reg_17 ((_ BitVec 2)) (_ BitVec 8))")
            .count(),
        1
    );
    assert_eq!(
        smt.matches("(declare-fun host_read_8 ((_ BitVec 2)) (_ BitVec 8))")
            .count(),
        1
    );
    assert!(smt.contains("(define-fun l_v2 () (_ BitVec 8) (host_read_8 t_"));
    assert!(smt.contains("(define-fun l_v3 () (_ BitVec 8) t_"));
    assert!(smt.contains("((_ zero_extend 56) l_v0)"));
}

#[test]
fn input_reads_use_dynamic_ordinals_without_clobbering_registers() {
    let function = ir(INPUT_SEQUENCE);
    for contract in [MemoryContract::Normal, MemoryContract::PreciseFaults] {
        let smt = equivalence_with_contract(&function, &function, contract)
            .expect("verified SMT fixture");
        assert!(smt.contains("(declare-fun host_read_8 ((_ BitVec 2)) (_ BitVec 8))"));
        assert!(smt.contains("(define-fun l_v0 () (_ BitVec 8) (host_read_8 (_ bv0 2)))"));
        assert!(smt.contains("(define-fun l_v1 () (_ BitVec 8) (host_read_8 t_"));
        assert!(smt.contains("(define-fun l_v2 () (_ BitVec 8) (_ bv7 8))"));
        assert!(!smt.contains("host_reg_17"));
    }
}

#[test]
fn rejects_cycles_and_incompatible_initial_state() {
    let cycle = ir("fn @loop() -> () { entry:\n jump entry\n }");
    let error = equivalence(&cycle, &cycle).expect_err("cyclic IR must not yield a proof");
    assert!(error.contains("acyclic"), "{error}");

    let left = ir("fn @left(%0: bv8) -> () { entry:\n ret\n }");
    let right = ir("fn @right(%0: bv16) -> () { entry:\n ret\n }");
    let error = equivalence(&left, &right).expect_err("cannot share differently typed inputs");
    assert!(error.contains("parameter widths"), "{error}");

    let left = ir("fn @left() -> () { entry:\n write_reg[2, bv8] 0:bv8\n ret\n }");
    let right = ir("fn @right() -> () { entry:\n write_reg[2, bv16] 0:bv16\n ret\n }");
    let error = equivalence(&left, &right).expect_err("inconsistent architectural register width");
    assert!(error.contains("width of register 2"), "{error}");

    let invalid = ir("fn @invalid() -> bv8 { entry:\n ret %0\n }");
    let error = equivalence(&invalid, &invalid).expect_err("invalid SSA must not yield a proof");
    assert!(error.starts_with("left: "), "{error}");
}

fn check_with_z3(queries: &[(String, &str)]) {
    let mut z3 = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start z3 CLI");
    let mut input = z3.stdin.take().expect("z3 stdin");
    for (smt, _) in queries {
        input.write_all(smt.as_bytes()).expect("send SMT query");
        writeln!(input, "(reset)").expect("reset z3 between queries");
    }
    drop(input);
    let output = z3.wait_with_output().expect("collect z3 result");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        stdout.lines().collect::<Vec<_>>(),
        queries.iter().map(|case| case.1).collect::<Vec<_>>()
    );
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_checks_dynamic_branches_host_responses_and_typed_exits() {
    check_with_z3(&queries(MemoryContract::Normal, &dynamic_branch_cases()));
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_distinguishes_input_events_and_precise_input_faults() {
    let (normal, precise) = input_event_cases();
    check_with_z3(&queries(MemoryContract::Normal, &normal));
    check_with_z3(&queries(MemoryContract::PreciseFaults, &precise));
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_checks_bitvectors_at_arithmetic_and_vector_boundaries() {
    check_with_z3(&queries(MemoryContract::Normal, &boundary_cases()));
}
