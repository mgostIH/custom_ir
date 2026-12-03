mod common;

use ir_lean::rules::proved_registry;

/// Opt-in: `cargo test -p ir-lean --test rules -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_every_registered_rewrite() {
    let output = common::check(
        &proved_registry().expect("valid registry"),
        r#"
-- Use the checked certificate, not an assumed rewrite.
example (x : BitVec 8) :
    8 ≤ 32 ∧ BitVec.zeroExtend 32 (BitVec.zeroExtend 16 x) = BitVec.zeroExtend 32 x := by
  apply IRRewrite.all_valid.zext_chain 32 16 8 x <;> decide

-- A narrowing to one bit accepts -1; adding its bias wraps to zero.
example :
    BitVec.ofBool (decide ((BitVec.truncate 1 (3 : BitVec 2)).signExtend 2 = 3)) =
    BitVec.ofBool ((3 + (1 : BitVec 2)).ult 2) := by
  exact (IRRewrite.all_valid.signed_narrow_fits 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2

-- Neither input mask covers the word by itself; the union does.
example : ((0x22 : BitVec 8) &&& 0x33) = 0x22 := by
  refine IRRewrite.all_valid.and_fact_identity 8 0x22 0x33
    (by decide) (by decide) (by decide) ?_
  exact ⟨0xdd, 0x22, by unfold IRRewrite.KnownZero; decide,
    by unfold IRRewrite.KnownOne; decide, by decide⟩

-- A narrowing to one bit followed by extension distinguishes zero fill
-- from sign fill, also at the largest width with host facts.
example : ((1 : BitVec 64).truncate 1).zeroExtend 64 = 1 := by
  refine IRRewrite.all_valid.zext_fact_roundtrip 64 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  unfold IRRewrite.FactZeroExt IRRewrite.KnownZero
  decide

example : ((BitVec.allOnes 64).truncate 1).signExtend 64 = BitVec.allOnes 64 := by
  refine IRRewrite.all_valid.sext_fact_roundtrip 64 1 (BitVec.allOnes 64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  apply Or.inr
  unfold IRRewrite.KnownOne
  decide

-- A folded constant addition may wrap at the original width.
example (x : BitVec 8) : (x + 250) + 10 = x + 4 := by
  apply IRRewrite.all_valid.idiom_add_constants 8 250 10 x <;> decide

-- The literal shift count is not reduced modulo the operand width.
example (x : BitVec 8) : (x * 7) <<< (8 : BitVec 8) = x * 0 := by
  apply IRRewrite.all_valid.idiom_shift_mul 8 7 8 x <;> decide

-- The signed division idiom rounds a negative, non-exact quotient toward zero.
example :
    BitVec.sshiftRight'
      ((-7 : BitVec 32) + (BitVec.sshiftRight' (-7 : BitVec 32) (31 : BitVec 32) >>> (30 : BitVec 32)))
      (2 : BitVec 32) = (-1 : BitVec 32) := by
  calc
    _ = BitVec.smtSDiv (-7 : BitVec 32) 4 := IRRewrite.all_valid.idiom_sdiv4_32 (-7)
    _ = _ := by decide

#print axioms IRRewrite.all_valid
"#,
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    // Audit transitive dependencies, not just warnings in this file. In
    // particular, reject sorryAx, native evaluation axioms and project axioms.
    let report = stdout.trim();
    if report != "'IRRewrite.all_valid' does not depend on any axioms" {
        let axioms = report
            .strip_prefix("'IRRewrite.all_valid' depends on axioms: [")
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
