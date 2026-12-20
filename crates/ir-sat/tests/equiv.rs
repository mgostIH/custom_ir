use ir_core::{
    MemoryContract::{Normal, PreciseFaults},
    ast::{Bits, Function, RegId, TrapReason, Width},
    text::parse,
};

use ir_sat::equiv::{
    Counterexample, Limit, Limits, ObservationKind, Outcome, equivalence, equivalence_with_contract,
    equivalence_with_limits,
};

fn ir(source: &str) -> Function {
    parse(source).expect("IR fixture parses")
}

fn different(left: &Function, right: &Function) -> Counterexample {
    equivalence(left, right)
        .expect("valid equivalence query")
        .expect("distinct behavior")
}

const L0: &str = "
fn @source(%value: bv8, %taken: bv1) -> (bv8, bv8) {
  entry:
    write_reg[17, bv8] %value
    %a: bv8 = read_input[4, bv8]
    br_if %taken, changed, join
  join:
    %cached: bv8 = read_reg[17, bv8]
    %b: bv8 = read_input[4, bv8]
    write_mem[bv8, le, align=1] 3:bv32, %cached
    ret %cached, %b
  changed:
    %sum: bv8 = add %a, %value
    write_reg[17, bv8] %sum
    jump join
}
";

#[test]
fn proves_actual_l0_to_l1_and_detects_missing_precise_input_snapshot() -> Result<(), String> {
    let source = ir(L0);
    let normal = ir_passes::canonical_body(&source, &ir_passes::ObservationContract::canonical(Normal, ir_passes::HostBus::GenericBus))?;
    let precise = ir_passes::canonical_body(&source, &ir_passes::ObservationContract::canonical(PreciseFaults, ir_passes::HostBus::GenericBus))?;
    assert_ne!(source, normal);
    assert_ne!(source, precise);
    assert!(equivalence(&source, &normal)?.is_none());
    assert!(equivalence_with_contract(&source, &precise, PreciseFaults)?.is_none());

    let counterexample = equivalence_with_contract(&source, &normal, PreciseFaults)?
        .expect("a fault at the first ReadInput sees the uncommitted write");
    assert_eq!(counterexample.ordinal, 0);
    assert_eq!(
        counterexample.left.kind,
        ObservationKind::ReadInput(4, Width::B8)
    );
    assert_eq!(counterexample.right.kind, counterexample.left.kind);
    assert_eq!(
        counterexample.left.registers[&RegId(17)],
        counterexample.inputs[0]
    );
    assert_eq!(
        counterexample.right.registers[&RegId(17)],
        counterexample.initial_registers[&RegId(17)]
    );
    assert_ne!(
        counterexample.inputs[0],
        counterexample.initial_registers[&RegId(17)]
    );
    Ok(())
}

const JOINED_READS: &str = "
fn @joined(%extra: bv1) -> (bv8, bv8) {
  entry:
    br_if %extra, barrier, join
  barrier:
    barrier[23]
    jump join
  join:
    %a: bv8 = read_input[4, bv8]
    %b: bv8 = read_input[4, bv8]
    ret %a, %b
}
";

const DUPLICATED_READS: &str = "
fn @duplicated(%p: bv1) -> (bv8, bv8) {
  entry:
    %not: bv1 = not %p
    br_if %not, short, long
  short:
    %a: bv8 = read_input[4, bv8]
    %b: bv8 = read_input[4, bv8]
    ret %a, %b
  long:
    barrier[23]
    %c: bv8 = read_input[4, bv8]
    %d: bv8 = read_input[4, bv8]
    ret %c, %d
}
";

#[test]
fn responses_are_shared_by_dynamic_ordinal_and_fresh_across_repeated_input_events()
-> Result<(), String> {
    let joined = ir(JOINED_READS);
    let duplicated = ir(DUPLICATED_READS);
    for contract in [Normal, PreciseFaults] {
        assert!(equivalence_with_contract(&joined, &duplicated, contract)?.is_none());
    }

    // Same ID and width, same event trace, but two distinct host responses are swapped.
    let swapped = ir(&DUPLICATED_READS.replace("ret %c, %d", "ret %d, %c"));
    let counterexample = different(&joined, &swapped);
    assert_eq!(counterexample.inputs, [Bits::from_u64(Width::B1, 1)]);
    assert_eq!(counterexample.ordinal, 3);
    assert_eq!(counterexample.left.kind, ObservationKind::Return);
    assert_eq!(counterexample.right.kind, ObservationKind::Return);
    let a = &counterexample.host_reads[&(1, Width::B8)];
    let b = &counterexample.host_reads[&(2, Width::B8)];
    assert_ne!(a, b);
    assert_eq!(counterexample.left.args, [a.clone(), b.clone()]);
    assert_eq!(counterexample.right.args, [b.clone(), a.clone()]);
    Ok(())
}

#[test]
fn keeps_ordered_inputs_even_when_their_results_are_unused() {
    let source = "
fn @inputs() -> () {
  entry:
    %a: bv8 = read_input[4, bv8]
    %b: bv8 = read_input[5, bv8]
    ret
}
";
    let left = ir(source);
    let mut reordered = left.clone();
    reordered.blocks[0].insts.swap(0, 1);
    let counterexample = different(&left, &reordered);
    assert_eq!(counterexample.ordinal, 0);
    assert_eq!(
        counterexample.left.kind,
        ObservationKind::ReadInput(4, Width::B8)
    );
    assert_eq!(
        counterexample.right.kind,
        ObservationKind::ReadInput(5, Width::B8)
    );

    let mut removed = left.clone();
    removed.blocks[0].insts.pop().expect("second read");
    let counterexample = different(&left, &removed);
    assert_eq!(counterexample.ordinal, 1);
    assert_eq!(
        counterexample.left.kind,
        ObservationKind::ReadInput(5, Width::B8)
    );
    assert_eq!(counterexample.right.kind, ObservationKind::Return);
}

#[test]
fn both_arms_of_one_target_assign_their_own_block_arguments() -> Result<(), String> {
    let joined = ir("
fn @joined(%p: bv1, %a: bv8, %b: bv8) -> (bv8, bv8) {
  entry:
    br_if %p, join(%a, %b), join(%b, %a)
  join(%x: bv8, %y: bv8):
    ret %x, %y
}
");
    let selected = "
fn @selected(%p: bv1, %a: bv8, %b: bv8) -> (bv8, bv8) {
  entry:
    %x: bv8 = select %p, %a, %b
    %y: bv8 = select %p, %b, %a
    ret %x, %y
}
";
    assert!(equivalence(&joined, &ir(selected))?.is_none());
    let wrong = ir(&selected.replace("select %p, %b, %a", "select %p, %a, %b"));
    let counterexample = different(&joined, &wrong);
    assert_eq!(counterexample.ordinal, 0);
    assert_ne!(counterexample.inputs[1], counterexample.inputs[2]);
    assert_ne!(counterexample.left.args, counterexample.right.args);
    Ok(())
}

#[test]
fn clobbers_use_the_same_dynamic_numbering_as_reads() -> Result<(), String> {
    let joined = ir("
fn @joined(%p: bv1) -> bv8 {
  entry:
    br_if %p, extra, join
  extra:
    %ignored: bv8 = read_input[4, bv8]
    jump join
  join:
    barrier[23]
    %after: bv8 = read_reg[17, bv8]
    ret %after
}
");
    let duplicated = "
fn @duplicated(%p: bv1) -> bv8 {
  entry:
    br_if %p, long, short
  short:
    barrier[23]
    %a: bv8 = read_reg[17, bv8]
    ret %a
  long:
    %ignored: bv8 = read_input[4, bv8]
    barrier[23]
    %b: bv8 = read_reg[17, bv8]
    ret %b
}
";
    assert!(equivalence_with_contract(&joined, &ir(duplicated), PreciseFaults)?.is_none());
    let stale = ir(&duplicated.replace("ret %b", "ret 0:bv8"));
    let counterexample = different(&joined, &stale);
    let resumed = &counterexample.host_registers[&(1, RegId(17))];
    assert_eq!(counterexample.inputs, [Bits::from_u64(Width::B1, 1)]);
    assert_eq!(counterexample.ordinal, 2);
    assert_eq!(&counterexample.left.args[0], resumed);
    assert_ne!(counterexample.right.args[0], *resumed);
    Ok(())
}

const CALLER: &str = "
fn @caller(%arg: bv8) -> (bv8, bv8, bv8) {
  entry:
    write_reg[17, bv8] %arg
    call 2:bv32, 129:bv8, resume(%arg)
  resume(%prior: bv8):
    %after: bv8 = read_reg[17, bv8]
    device_write[9, bv8] %after
    %result: bv8 = device_read[8, bv8]
    trap[7]
    ret %prior, %after, %result
}
";

#[test]
fn compares_call_arguments_and_models_resumed_registers_and_host_reads() -> Result<(), String> {
    let caller = ir(CALLER);
    assert!(equivalence(&caller, &ir(&CALLER.replace("129:bv8", "129:bv64")))?.is_none());

    let changes_context = ir(&CALLER.replace("2:bv32, 129", "3:bv32, 129"));
    let counterexample = different(&caller, &changes_context);
    assert_eq!(counterexample.ordinal, 0);
    assert_eq!(counterexample.left.kind, ObservationKind::Call);
    assert_eq!(counterexample.left.args[1], Bits::from_u64(Width::B64, 129));
    assert_eq!(
        counterexample.left.registers[&RegId(17)],
        counterexample.inputs[0]
    );

    let stale = ir(&CALLER.replace("ret %prior, %after, %result", "ret %prior, %prior, 0:bv8"));
    let counterexample = different(&caller, &stale);
    assert_eq!(counterexample.ordinal, 4);
    assert_eq!(counterexample.left.args[0], counterexample.inputs[0]);
    assert_eq!(
        counterexample.left.args[1],
        counterexample.host_registers[&(0, RegId(17))]
    );
    assert_eq!(
        counterexample.left.args[2],
        counterexample.host_reads[&(2, Width::B8)]
    );
    assert_eq!(
        counterexample.left.registers[&RegId(17)],
        counterexample.host_registers[&(3, RegId(17))]
    );
    assert_ne!(counterexample.left.args, counterexample.right.args);
    Ok(())
}

#[test]
fn compares_access_metadata_and_typed_control_exits() -> Result<(), String> {
    let memory =
        "fn @mem() -> bv8 { entry:\n %a: bv8 = read_mem[bv8, le, align=1] 16:bv8\n ret %a\n }";
    let left = ir(memory);
    assert!(equivalence(&left, &ir(&memory.replace("16:bv8", "16:bv64")))?.is_none());
    for changed in [
        memory.replace("16:bv8", "17:bv8"),
        memory.replace("le, align=1", "be, align=2"),
    ] {
        assert_eq!(different(&left, &ir(&changed)).ordinal, 0);
    }

    let jump = "fn @exit() -> () { entry:\n indirect_jump 2:bv32, 16:bv8\n }";
    let left = ir(jump);
    assert!(equivalence(&left, &ir(&jump.replace("16:bv8", "16:bv64")))?.is_none());
    let trap = ir("fn @exit() -> () { entry:\n trap_exit[7]\n }");
    let counterexample = different(&left, &trap);
    assert_eq!(counterexample.left.kind, ObservationKind::IndirectJump);
    assert_eq!(
        counterexample.right.kind,
        ObservationKind::TrapExit(TrapReason::Arch(7))
    );
    let trap_event = ir("fn @exit() -> () { entry:\n trap[7]\n ret\n }");
    assert_eq!(
        different(&trap, &trap_event).right.kind,
        ObservationKind::Trap(TrapReason::Arch(7))
    );

    let byte = ir("fn @byte() -> bv8 { entry:\n ret 7:bv8\n }");
    let wide = ir("fn @wide() -> bv16 { entry:\n ret 7:bv16\n }");
    let counterexample = different(&byte, &wide);
    assert_eq!(counterexample.left.args[0].width(), Width::B8);
    assert_eq!(counterexample.right.args[0].width(), Width::B16);
    Ok(())
}

#[test]
fn compares_the_register_union_even_if_only_one_side_mentions_a_cell() {
    let untouched = ir("fn @inert() -> () { entry:\n ret\n }");
    let changed = ir("fn @changed() -> () { entry:\n write_reg[17, bv8] 7:bv8\n ret\n }");
    let counterexample = different(&untouched, &changed);
    assert_eq!(counterexample.ordinal, 0);
    assert_eq!(
        counterexample.left.registers[&RegId(17)],
        counterexample.initial_registers[&RegId(17)]
    );
    assert_eq!(
        counterexample.right.registers[&RegId(17)],
        Bits::from_u64(Width::B8, 7)
    );
    assert_ne!(
        counterexample.left.registers,
        counterexample.right.registers
    );
}

#[test]
fn rejects_cycles_fp_and_incompatible_initial_state() {
    let inert = ir("fn @inert() -> () { entry:\n ret\n }");
    let cycle = ir("fn @cycle() -> () { entry:\n jump entry\n }");
    let error = equivalence(&inert, &cycle).expect_err("cyclic CFG");
    assert!(
        error.contains("right: ") && error.contains("acyclic"),
        "{error}"
    );

    let fp = ir("
fn @fp() -> () {
  entry:
    br_if 0:bv1, cold, done
  cold:
    %r: bv32, %f: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, 0:bv3
    jump done
  done:
    ret
}
");
    let error =
        equivalence(&fp, &inert).expect_err("Fp must be rejected even on an infeasible path");
    assert!(
        error.contains("left: ") && error.contains("floating point"),
        "{error}"
    );

    let byte = ir("fn @byte(%a: bv8) -> () { entry:\n ret\n }");
    let word = ir("fn @word(%a: bv16) -> () { entry:\n ret\n }");
    let error = equivalence(&byte, &word).expect_err("mismatched parameter widths");
    assert!(error.contains("parameter widths"), "{error}");

    let byte = ir("fn @byte() -> () { entry:\n write_reg[17, bv8] 7:bv8\n ret\n }");
    let word = ir("fn @word() -> () { entry:\n write_reg[17, bv16] 7:bv16\n ret\n }");
    let error = equivalence(&byte, &word).expect_err("mismatched register widths");
    assert!(error.contains("width of register 17"), "{error}");
    assert!(matches!(
        equivalence_with_limits(&byte, &word, Normal, Limits::default()),
        Err(ir_sat::equiv::EquivError::Unsupported(reason)) if reason.contains("width of register 17")
    ));
}

#[test]
fn limited_equivalence_never_accepts_an_exhausted_aig_or_sat_query() -> Result<(), ir_sat::equiv::EquivError> {
    let left = ir("fn @logic(%a: bv2, %b: bv2) -> (bv2) {\n\
        entry:\n %r: bv2 = and %a, %b\n ret %r\n}");
    let right = ir("fn @logic(%a: bv2, %b: bv2) -> (bv2) {\n entry:\n ret %a\n}");
    let limits = Limits::default();
    assert!(matches!(
        equivalence_with_limits(&left, &left, Normal, Limits { max_aig_nodes: 4, ..limits })?,
        Outcome::Inconclusive(Limit::AigNodes)
    ));
    assert!(matches!(
        equivalence_with_limits(&left, &right, Normal, Limits { max_sat_ticks: 1, ..limits })?,
        Outcome::Inconclusive(Limit::SatTicks)
    ));
    assert!(matches!(
        equivalence_with_limits(&left, &left, Normal, limits)?,
        Outcome::Equivalent
    ));
    let Outcome::Different(witness) = equivalence_with_limits(&left, &right, Normal, limits)? else {
        panic!("different results require a witness");
    };
    assert_eq!(witness.ordinal, 0);
    assert_eq!(witness.left.args[0].low_u64(), witness.inputs[0].low_u64() & witness.inputs[1].low_u64());
    assert_eq!(witness.right.args[0], witness.inputs[0]);
    assert_ne!(witness.left.args, witness.right.args);
    Ok(())
}

#[test]
fn limits_bound_input_scanning_and_expanded_host_register_responses() -> Result<(), ir_sat::equiv::EquivError> {
    use std::fmt::Write as _;
    let mut source = String::from("fn @events() -> () {\n entry:\n");
    for i in 0..32 {
        writeln!(source, " %r{i}: bv1 = read_reg[{i}, bv1]").expect("writing to a String");
    }
    for _ in 0..32 {
        source.push_str(" barrier[23]\n");
    }
    source.push_str(" ret\n}");
    let function = ir(&source);
    let limits = Limits { max_work: 1000, ..Limits::default() };
    assert_eq!(limits.check_input(&function), Ok(()));
    assert_eq!(Limits { max_work: 2, ..limits }.check_input(&function), Err(Limit::Work));
    assert!(matches!(
        equivalence_with_limits(&function, &function, Normal, limits)?,
        Outcome::Inconclusive(Limit::Work)
    ));
    assert!(matches!(
        equivalence_with_limits(&function, &function, Normal, Limits::default())?,
        Outcome::Equivalent
    ));
    Ok(())
}
