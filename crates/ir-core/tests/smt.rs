use std::io::Write;
use std::process::{Command, Stdio};

use ir_core::{
    MemoryContract,
    ast::Function,
    smt::{equivalence, equivalence_with_contract},
    text::parse,
};

fn ir(source: &str) -> Function {
    parse(source).expect("IR fixture parses")
}

fn query(left: &str, right: &str) -> String {
    equivalence(&ir(left), &ir(right)).expect("verified SMT fixture")
}

const DIAMOND: &str = "
fn @diamond(%0: bv8, %1: bv8) -> bv8 {
  bb0:
    %2: bv1 = slt %0, %1
    br_if %2, bb2, bb3
  bb1(%6: bv8):
    ret %6
  bb2:
    %3: bv8 = add %0, %1
    jump bb1(%3)
  bb3:
    jump bb1(%1)
}
";

const SELECT: &str = "
fn @select(%0: bv8, %1: bv8) -> bv8 {
  bb0:
    %2: bv8 = add %0, %1
    %3: bv1 = slt %0, %1
    %4: bv8 = select %3, %2, %1
    ret %4
}
";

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

const HOST_DIAMOND: &str = "
fn @host(%0: bv8, %1: bv1) -> bv8 {
  bb0:
    write_reg[17, bv8] %0
    br_if %1, bb1, bb2
  bb1:
    barrier[23]
    jump bb2
  bb2:
    %2: bv8 = read_mem[bv8, le, align=1] %0
    %3: bv8 = read_reg[17, bv8]
    device_write[9, bv8] %3
    ret %2
}
";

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

const INPUT_SEQUENCE: &str = "
fn @inputs() -> (bv8, bv8, bv8) {
  entry:
    write_reg[17, bv8] 7:bv8
    %0: bv8 = read_input[4, bv8]
    write_mem[bv8, le, align=1] 0:bv8, 41:bv8
    %1: bv8 = read_input[4, bv8]
    %2: bv8 = read_reg[17, bv8]
    ret %0, %1, %2
}
";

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

fn check_with_z3(contract: MemoryContract, cases: &[(&str, &str, &str)]) {
    let mut z3 = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start z3 CLI");
    let mut input = z3.stdin.take().expect("z3 stdin");
    for (left, right, _) in cases {
        let smt = equivalence_with_contract(&ir(left), &ir(right), contract)
            .expect("verified SMT fixture");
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
        cases.iter().map(|case| case.2).collect::<Vec<_>>()
    );
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_checks_dynamic_branches_host_responses_and_typed_exits() {
    let reversed = HOST_DIAMOND
        .replace(
            "br_if %1, bb1, bb2",
            "%4: bv1 = not %1\n    br_if %4, bb2, bb1",
        )
        .replace(
            "= read_mem[bv8, le, align=1] %0",
            "= read_mem[bv8, le, align=1] %5",
        )
        .replace("bb2:\n    %2", "bb2:\n    %5: bv32 = zext[bv32] %0\n    %2");
    let different_access = reversed.replace("le, align=1", "be, align=1");
    let different_order = reversed
        .replace("    barrier[23]\n", "")
        .replace("    ret %2", "    barrier[23]\n    ret %2");
    let different_reg = reversed.replace("device_write[9, bv8] %3", "device_write[9, bv8] %0");
    let different_state = reversed.replace("    ret %2", "    write_reg[17, bv8] %3\n    ret %2");
    let wrong_select = SELECT.replace("select %3, %2, %1", "select %3, %1, %2");
    let indirect = "fn @indirect() -> () { entry:\n indirect_jump 1:bv32, 7:bv8\n }";
    let indirect_wide = "fn @wide() -> () { entry:\n indirect_jump 1:bv32, 7:bv64\n }";
    let indirect_context = "fn @context() -> () { entry:\n indirect_jump 2:bv32, 7:bv64\n }";
    let trap = "fn @trap() -> () { entry:\n trap_exit[7]\n }";
    let trap_event = "fn @trap_event() -> () { entry:\n trap[7]\n ret\n }";
    let byte = "fn @byte() -> bv8 { entry:\n ret 7:bv8\n }";
    let word = "fn @word() -> bv16 { entry:\n ret 7:bv16\n }";
    check_with_z3(
        MemoryContract::Normal,
        &[
            (DIAMOND, SELECT, "unsat"),
            (DIAMOND, &wrong_select, "sat"),
            (HOST_DIAMOND, &reversed, "unsat"),
            (HOST_DIAMOND, &different_access, "sat"),
            (HOST_DIAMOND, &different_order, "sat"),
            (HOST_DIAMOND, &different_reg, "sat"),
            (HOST_DIAMOND, &different_state, "sat"),
            (indirect, indirect_wide, "unsat"),
            (indirect, indirect_context, "sat"),
            (indirect, trap, "sat"),
            (trap, trap_event, "sat"),
            (byte, word, "sat"),
        ],
    );
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_distinguishes_input_events_and_precise_input_faults() {
    let moved_write = INPUT_SEQUENCE.replace(
        "    write_reg[17, bv8] 7:bv8\n    %0: bv8 = read_input[4, bv8]",
        "    %0: bv8 = read_input[4, bv8]\n    write_reg[17, bv8] 7:bv8",
    );
    let reordered = INPUT_SEQUENCE.replace(
        "    write_mem[bv8, le, align=1] 0:bv8, 41:bv8\n    %1: bv8 = read_input[4, bv8]",
        "    %1: bv8 = read_input[4, bv8]\n    write_mem[bv8, le, align=1] 0:bv8, 41:bv8",
    );
    let swapped_results = INPUT_SEQUENCE.replace("ret %0, %1, %2", "ret %1, %0, %2");
    let single_input = "fn @input() -> bv8 { entry:\n %0: bv8 = read_input[4, bv8]\n ret %0\n }";
    let other_id = single_input.replace("read_input[4", "read_input[5");
    let device = single_input.replace("read_input", "device_read");
    check_with_z3(
        MemoryContract::Normal,
        &[
            (INPUT_SEQUENCE, &moved_write, "unsat"),
            (INPUT_SEQUENCE, &reordered, "sat"),
            (INPUT_SEQUENCE, &swapped_results, "sat"),
            (single_input, &other_id, "sat"),
            (single_input, &device, "sat"),
        ],
    );
    check_with_z3(
        MemoryContract::PreciseFaults,
        &[(INPUT_SEQUENCE, &moved_write, "sat")],
    );
}

#[test]
#[ignore = "requires z3 CLI"]
fn solver_checks_bitvectors_at_arithmetic_and_vector_boundaries() {
    let ops = "
fn @ops() -> (bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8,
             bv1, bv1, bv1, bv1, bv1, bv1, bv8, bv8, bv8, bv8,
             bv8, bv1, bv1, bv8, bv1, bv1, bv8, bv1, bv1, bv8, bv1, bv1,
             bv65, bv65, bv65, bv9, bv9, bv9, bv9, bv32, bv32, bv8, bv8, bv16, bv16, bv8, bv8, bv8) {
  entry:
    %0: bv8 = add 242:bv8, 38:bv8
    %1: bv8 = sub 242:bv8, 38:bv8
    %2: bv8 = mul 242:bv8, 38:bv8
    %3: bv8 = udiv 242:bv8, 38:bv8
    %4: bv8 = sdiv 242:bv8, 38:bv8
    %5: bv8 = urem 242:bv8, 38:bv8
    %6: bv8 = srem 242:bv8, 38:bv8
    %7: bv8 = and 242:bv8, 38:bv8
    %8: bv8 = or 242:bv8, 38:bv8
    %9: bv8 = xor 242:bv8, 38:bv8
    %10: bv8 = shl 242:bv8, 38:bv8
    %11: bv8 = lshr 242:bv8, 38:bv8
    %12: bv8 = ashr 242:bv8, 38:bv8
    %13: bv8 = rol 242:bv8, 38:bv8
    %14: bv1 = eq 242:bv8, 38:bv8
    %15: bv1 = ne 242:bv8, 38:bv8
    %16: bv1 = ult 242:bv8, 38:bv8
    %17: bv1 = ule 242:bv8, 38:bv8
    %18: bv1 = slt 242:bv8, 38:bv8
    %19: bv1 = sle 242:bv8, 38:bv8
    %20: bv8 = ror 242:bv8, 38:bv8
    %21: bv8 = sdiv 242:bv8, 0:bv8
    %22: bv8 = sdiv 38:bv8, 0:bv8
    %23: bv8 = sdiv 128:bv8, 255:bv8
    %24: bv8, %25: bv1, %26: bv1 = adc 127:bv8, 0:bv8, 1:bv1
    %27: bv8, %28: bv1, %29: bv1 = adc 255:bv8, 0:bv8, 1:bv1
    %30: bv8, %31: bv1, %32: bv1 = sbb 128:bv8, 0:bv8, 1:bv1
    %33: bv8, %34: bv1, %35: bv1 = sbb 0:bv8, 255:bv8, 1:bv1
    %36: bv65 = clz 0x10000000000000000:bv65
    %37: bv65 = ctz 0x10000000000000000:bv65
    %38: bv65 = popcnt 0x10000000000000001:bv65
    %39: bv9 = clz 32:bv9
    %40: bv9 = ctz 32:bv9
    %41: bv9 = clz 0:bv9
    %42: bv9 = ctz 0:bv9
    %43: bv32 = lane_map[bv8, add] 0xff00ff80:bv32, 0x01ff0180:bv32
    %44: bv32 = byte_select 0x11223344:bv32, 0x040002ff:bv32
    %45: bv8 = byte_select 7:bv8, 32:bv8
    %46: bv8 = extract[5, bv8] 0x1810:bv13
    %47: bv16 = zext[bv16] 255:bv8
    %48: bv16 = sext[bv16] 128:bv8
    %49: bv8 = trunc[bv8] 0xfecb:bv16
    %50: bv8 = concat 0xa:bv4, 0x5:bv4
    %51: bv8 = neg 4:bv8
    ret %0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15, %16, %17, %18, %19, %20, %21, %22, %23, %24, %25, %26, %27, %28, %29, %30, %31, %32, %33, %34, %35, %36, %37, %38, %39, %40, %41, %42, %43, %44, %45, %46, %47, %48, %49, %50, %51
}
";
    let expected = "
fn @expected() -> (bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8, bv8,
                  bv1, bv1, bv1, bv1, bv1, bv1, bv8, bv8, bv8, bv8,
                  bv8, bv1, bv1, bv8, bv1, bv1, bv8, bv1, bv1, bv8, bv1, bv1,
                  bv65, bv65, bv65, bv9, bv9, bv9, bv9, bv32, bv32, bv8, bv8, bv16, bv16, bv8, bv8, bv8) {
  entry:
    ret 24:bv8, 204:bv8, 236:bv8, 6:bv8, 0:bv8, 14:bv8, 242:bv8, 34:bv8, 246:bv8, 212:bv8, 0:bv8, 0:bv8, 255:bv8, 188:bv8, 0:bv1, 1:bv1, 0:bv1, 0:bv1, 1:bv1, 1:bv1, 203:bv8, 1:bv8, 255:bv8, 128:bv8, 128:bv8, 0:bv1, 1:bv1, 0:bv8, 1:bv1, 0:bv1, 127:bv8, 0:bv1, 1:bv1, 0:bv8, 1:bv1, 0:bv1, 0:bv65, 64:bv65, 2:bv65, 3:bv9, 5:bv9, 9:bv9, 9:bv9, 0x00ff0000:bv32, 0x00442200:bv32, 0:bv8, 192:bv8, 255:bv16, 0xff80:bv16, 203:bv8, 165:bv8, 252:bv8
}
";
    check_with_z3(MemoryContract::Normal, &[(ops, expected, "unsat")]);
}
