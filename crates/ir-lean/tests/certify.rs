mod common;

use ir_analysis::value::{Relation, ValueAnalysis, analyze};
use ir_core::{
    ast::{BlockId, Function, Operand, ValueId},
    text::parse,
};
use ir_lean::certify::export;
use std::fmt::Write as _;

// Run the kernel tests with `cargo test -p ir-lean --test certify -- --ignored`.
// Cargo runs them from the package directory, whose lean-toolchain pins 4.35.0.
const TEST_PRELUDE: &str = r#"
namespace CustomIR.CertifyTests

private def amendBlock (amend : BlockCert → BlockCert) : Nat → Certificate → Certificate
  | 0, block :: rest => amend block :: rest
  | i + 1, block :: rest => block :: amendBlock amend i rest
  | _, [] => []

private def atBlock (index : Nat) (test : BlockCert → Bool) : Bool :=
  match exportedCertificate[index]? with
  | some block => test block
  | none => false
"#;

fn bounds(analysis: &ValueAnalysis, block: u32, id: ValueId) -> Option<(u64, u64)> {
    analysis
        .operand(BlockId(block), &Operand::Value(id))
        .and_then(|value| value.unsigned())
}

fn check_export(
    f: &Function,
    analysis: &ValueAnalysis,
    assertions: &str,
    case_theorems: &[&str],
) -> Result<(), String> {
    let source = export(f, analysis)?;
    let mut audit = String::from(TEST_PRELUDE);
    audit.push_str(assertions);
    audit.push_str("\nend CustomIR.CertifyTests\n");
    let theorems = [
        "CustomIR.checkCertificate_sound",
        "CustomIR.exportedCertificate_valid",
        "CustomIR.exportedCertificate_sound",
    ]
    .into_iter()
    .map(String::from)
    .chain(
        case_theorems
            .iter()
            .map(|name| format!("CustomIR.CertifyTests.{name}")),
    )
    .collect::<Vec<_>>();
    for theorem in &theorems {
        writeln!(audit, "#print axioms {theorem}").expect("write axiom command");
    }

    let output = common::check(&source, &audit);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut reports = stdout.lines();
    for theorem in theorems {
        let prefix = format!("'{theorem}' ");
        let report = reports.next().expect("missing Lean axiom report");
        let dependencies = report
            .strip_prefix(&prefix)
            .unwrap_or_else(|| panic!("expected a report for {theorem}: {report}"));
        if dependencies != "does not depend on any axioms" {
            let axioms = dependencies
                .strip_prefix("depends on axioms: [")
                .and_then(|s| s.strip_suffix(']'))
                .unwrap_or_else(|| panic!("unexpected Lean axiom report: {report}"));
            for axiom in axioms.split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Classical.choice" | "Quot.sound"),
                    "{report}"
                );
            }
        }
    }
    assert_eq!(reports.next(), None, "unexpected Lean output: {stdout}");
    Ok(())
}

fn variable_bound(bits: u16) -> Result<(), String> {
    let f = parse(&format!(
        "fn @variable_bound(%raw: bv3) -> bv{bits} {{
        entry:
            %limit: bv{bits} = zext[bv{bits}] %raw
            %start: bv{bits} = const 0
            %valid: bv1 = ule %start, %limit
            br_if %valid, header(%start), invalid
        header(%i: bv{bits}):
            %more: bv1 = ult %i, %limit
            br_if %more, body, done
        body:
            %next: bv{bits} = add %i, 1:bv{bits}
            jump header(%next)
        done:
            ret %i
        invalid:
            ret 0:bv{bits}
        }}"
    ))?;
    let analysis = analyze(&f)?;
    let limit = f.blocks[0].insts[0].results[0].id;
    let i = f.blocks[1].params[0].id;
    // Knowing only the widths after widening is not enough for this fixture.
    assert_eq!(bounds(&analysis, 1, i), Some((0, 7)));
    assert_eq!(bounds(&analysis, 2, i), Some((0, 6)));
    assert!(analysis.relation(BlockId(1), i, limit, Relation::Ule));
    assert!(analysis.relation(BlockId(2), i, limit, Relation::Ult));
    assert!(analysis.relation(BlockId(3), limit, i, Relation::Ule));

    check_export(
        &f,
        &analysis,
        &format!(
            r#"
private def endpointTooSmall : Certificate :=
  amendBlock (fun b => {{ b with facts := b.facts.map fun x =>
    if x.id == {i} then {{ x with hi := x.hi - 1 }} else x }}) 1 exportedCertificate

theorem variable_bound_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 1 (fun b => b.reachable && b.facts.any (fun x =>
      x.id == {i} && x.lo == 0 && x.hi == 7)) = true ∧
    atBlock 1 (fun b => b.relations.any (fun r =>
      r.lhs == {i} && r.rhs == {limit} &&
      (match r.rel with | .ule => true | _ => false))) = true ∧
    atBlock 2 (fun b => b.relations.any (fun r =>
      r.lhs == {i} && r.rhs == {limit} &&
      (match r.rel with | .ult => true | _ => false))) = true :=
  ⟨exportedCertificate_valid, by decide, by decide, by decide⟩

-- Input 7 reaches header with i = 7. Only the unsigned upper endpoint changes.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem endpoint_off_by_one_rejected :
    checkCertificate exportedFunction endpointTooSmall = false := by decide
"#,
            i = i.0,
            limit = limit.0,
        ),
        &["variable_bound_accepted", "endpoint_off_by_one_rejected"],
    )
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn variable_bound_pentagon_and_endpoint() -> Result<(), String> {
    variable_bound(4)
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn wide_header_with_a_narrow_counter_range() -> Result<(), String> {
    variable_bound(32)
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn boolean_flags_widened_eq_ne_and_reachable_arm() -> Result<(), String> {
    let f = parse(
        "fn @flags(%a: bv1) -> bv1 {
        entry:
            %zero: bv1 = and %a, 0:bv1
            %one: bv1 = or %zero, 1:bv1
            %toggle: bv1 = xor %zero, %one
            %flag: bv1 = xor %a, %toggle
            %word: bv8 = zext[bv8] %flag
            %eq: bv1 = eq %word, 0:bv8
            br_if %eq, clear, set
        clear:
            ret %zero
        set:
            %ne: bv1 = ne 0:bv8, %word
            br_if %ne, confirmed, impossible
        confirmed:
            ret %flag
        impossible:
            ret %one
        }",
    )?;
    let analysis = analyze(&f)?;
    let [zero, one, toggle] = [0, 1, 2].map(|idx| f.blocks[0].insts[idx].results[0].id);
    assert_eq!(bounds(&analysis, 0, zero), Some((0, 0)));
    for id in [one, toggle] {
        assert_eq!(bounds(&analysis, 0, id), Some((1, 1)));
    }
    assert!(analysis.reachable(BlockId(2)));
    assert!(analysis.reachable(BlockId(3)));
    assert!(!analysis.reachable(BlockId(4)));

    check_export(
        &f,
        &analysis,
        &format!(
            r#"
private def reachabilityOnlyArm : Certificate :=
  amendBlock (fun b => {{ b with facts := [], relations := [] }}) 1 exportedCertificate

private def falselyDeadFlagArm : Certificate :=
  amendBlock (fun b => {{ b with reachable := false }}) 1 reachabilityOnlyArm

private def fixedBit (id value : Nat) (b : BlockCert) : Bool :=
  b.facts.any fun x => x.id == id && x.width == 1 && x.lo == value && x.hi == value

theorem widened_flags_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 0 (fun b => fixedBit {zero} 0 b && fixedBit {one} 1 b &&
      fixedBit {toggle} 1 b) = true ∧
    atBlock 1 (fun b => b.reachable) = true ∧
    atBlock 3 (fun b => b.reachable) = true ∧
    atBlock 4 (fun b => !b.reachable) = true :=
  ⟨exportedCertificate_valid, by decide, by decide, by decide, by decide⟩

-- Strip the clear arm's optional facts before flipping reachability so the
-- negative proof cannot succeed just because a dead arm carries facts.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reachability_only_arm_accepted :
    checkCertificate exportedFunction reachabilityOnlyArm = true := by decide

-- a = 1 takes the clear arm.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reachable_flag_arm_rejected :
    checkCertificate exportedFunction falselyDeadFlagArm = false := by decide
"#,
            zero = zero.0,
            one = one.0,
            toggle = toggle.0,
        ),
        &[
            "widened_flags_accepted",
            "reachability_only_arm_accepted",
            "reachable_flag_arm_rejected",
        ],
    )
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn reflexive_bv1_and_is_not_a_comparison() -> Result<(), String> {
    let f = parse("fn @both(%x: bv1) -> bv1 {
        entry:
            %cond: bv1 = and %x, %x
            br_if %cond, yes, no
        yes:
            ret 1:bv1
        no:
            ret 0:bv1
        }")?;
    check_export(&f, &analyze(&f)?, r#"
private def deadAndArm : Certificate :=
  amendBlock (fun b => { b with reachable := false, facts := [], relations := [] })
    1 exportedCertificate
theorem dead_and_rejected : checkCertificate exportedFunction deadAndArm = false := by decide
"#, &["dead_and_rejected"])
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn false_relation_on_equal_operands() -> Result<(), String> {
    let f = parse(
        "fn @equality(%a: bv2, %b: bv2) -> bv2 {
        entry:
            %same: bv1 = eq %a, %b
            br_if %same, equal, different
        equal:
            ret %a
        different:
            ret %b
        }",
    )?;
    let analysis = analyze(&f)?;
    let a = f.params[0].id;
    let b = f.params[1].id;
    // Equality is symmetric, but the exporter may use a canonical orientation.
    let (a, b, _) = analysis
        .relations(BlockId(1))
        .find(|&(lhs, rhs, rel)| {
            rel == Relation::Eq && ((lhs, rhs) == (a, b) || (lhs, rhs) == (b, a))
        })
        .expect("reachable equal arm must carry equality");
    check_export(
        &f,
        &analysis,
        &format!(
            r#"
private def intendedEquality (r : RelFact) : Bool :=
  r.lhs == {a} && r.rhs == {b} && (match r.rel with | .eq => true | _ => false)

private def corruptEquality (r : RelFact) : RelFact :=
  match intendedEquality r with
  | true => {{ r with rel := .ult }}
  | false => r

private def falselyOrdered : Certificate :=
  amendBlock (fun b => {{ b with relations := b.relations.map corruptEquality }})
    1 exportedCertificate

theorem equal_arm_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 1 (fun b => b.reachable && b.relations.any intendedEquality) = true :=
  ⟨exportedCertificate_valid, by decide⟩

-- Both operands can be 0 at the equal-arm terminator, so .ult is false.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem false_relation_rejected :
    checkCertificate exportedFunction falselyOrdered = false := by decide
"#,
            a = a.0,
            b = b.0,
        ),
        &["equal_arm_accepted", "false_relation_rejected"],
    )
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn emerald_checksum_core() -> Result<(), String> {
    // Scaled dataflow from the real Thumb CalculateChecksum in
    // emerald-save/src/image.rs (CALC): accumulate loaded words, increment
    // and truncate the index, then add the upper and lower halves of the sum
    // and keep only the low half. Specialize the word count to three and
    // replace the host memory read by an arbitrary small word at each visit.
    let f = parse(
        "fn @checksum() -> bv2 {
        entry:
            jump header(0:bv3, 0:bv4)
        header(%i: bv3, %sum: bv4):
            %more: bv1 = ult %i, 3:bv3
            br_if %more, body, done
        body:
            %loaded: bv2 = read_input[1, bv2]
            %word: bv4 = zext[bv4] %loaded
            %total: bv4 = add %sum, %word
            %wide_index: bv4 = zext[bv4] %i
            %increment: bv4 = add %wide_index, 1:bv4
            %next: bv3 = trunc[bv3] %increment
            jump header(%next, %total)
        done:
            %high: bv4 = lshr %sum, 2:bv4
            %folded: bv4 = add %sum, %high
            %low: bv2 = trunc[bv2] %folded
            ret %low
        }",
    )?;
    let analysis = analyze(&f)?;
    let i = f.blocks[1].params[0].id;
    assert_eq!(bounds(&analysis, 3, i), Some((3, 3)));
    check_export(
        &f,
        &analysis,
        &format!(
            r#"
theorem checksum_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 3 (fun b => b.reachable && b.facts.any (fun x =>
      x.id == {i} && x.lo == 3 && x.hi == 3)) = true :=
  ⟨exportedCertificate_valid, by decide⟩
"#,
            i = i.0,
        ),
        &["checksum_accepted"],
    )
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn event_search_core() -> Result<(), String> {
    let f = parse(
        "fn @event_search() -> (bv3, bv2) {
        entry:
            jump scan(0:bv3)
        scan(%i: bv3):
            %more: bv1 = ult %i, 5:bv3
            br_if %more, inspect, missing
        inspect:
            %sample: bv2 = read_input[42, bv2]
            %same: bv1 = eq %sample, 2:bv2
            br_if %same, hit, advance
        advance:
            %next: bv3 = add %i, 1:bv3
            jump scan(%next)
        hit:
            ret %i, %sample
        missing:
            ret %i, 0:bv2
        }",
    )?;
    let analysis = analyze(&f)?;
    let i = f.blocks[1].params[0].id;
    let sample = f.blocks[2].insts[0].results[0].id;
    assert_eq!(bounds(&analysis, 4, sample), Some((2, 2)));
    assert_eq!(bounds(&analysis, 5, i), Some((5, 5)));
    check_export(
        &f,
        &analysis,
        &format!(
            r#"
theorem event_search_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 4 (fun b => b.reachable && b.facts.any (fun x =>
      x.id == {sample} && x.lo == 2 && x.hi == 2)) = true ∧
    atBlock 5 (fun b => b.reachable && b.facts.any (fun x =>
      x.id == {i} && x.lo == 5 && x.hi == 5)) = true :=
  ⟨exportedCertificate_valid, by decide, by decide⟩
"#,
            i = i.0,
            sample = sample.0,
        ),
        &["event_search_accepted"],
    )
}

#[test]
#[ignore = "requires Lean 4.35.0"]
fn guarded_immediate_initializes_a_strict_loop_bound() -> Result<(), String> {
    let f = parse(
        "fn @guarded_immediate(%raw: bv3) -> bv32 {
        entry:
            %limit: bv32 = zext[bv32] %raw
            %empty: bv1 = ule %limit, 0:bv32
            br_if %empty, reject, header(0:bv32)
        header(%i: bv32):
            %next: bv32 = add %i, 1:bv32
            %more: bv1 = ult %next, %limit
            br_if %more, header(%next), done
        done:
            ret %i
        reject:
            ret 0:bv32
        }",
    )?;
    let analysis = analyze(&f)?;
    let limit = f.blocks[0].insts[0].results[0].id;
    let i = f.blocks[1].params[0].id;
    assert!(analysis.relation(BlockId(1), i, limit, Relation::Ult));
    check_export(
        &f,
        &analysis,
        &format!(
            r#"
theorem guarded_literal_bound_accepted :
    checkCertificate exportedFunction exportedCertificate = true ∧
    atBlock 1 (fun b => b.reachable && b.relations.any (fun r =>
      r.lhs == {i} && r.rhs == {limit} &&
      (match r.rel with | .ult => true | _ => false))) = true :=
  ⟨exportedCertificate_valid, by decide⟩
"#,
            i = i.0,
            limit = limit.0,
        ),
        &["guarded_literal_bound_accepted"],
    )
}
