mod common;

use ir_lean::rules::obligations;

/// Opt-in: `cargo test -p ir-lean --test rules lean_elaborates -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_elaborates_registry_and_checks_guarded_rewrite() {
    let output = common::check(
        &obligations().expect("valid registry"),
        r#"
set_option warningAsError true

-- A consumer can derive the RHS width domain; it is not an extra premise.
example (rule : IRRewrite.zext_chain) (x : BitVec 8) :
    8 ≤ 32 ∧ BitVec.zeroExtend 32 (BitVec.zeroExtend 16 x) = BitVec.zeroExtend 32 x := by
  apply rule 32 16 8 x <;> decide

theorem checked_shl_saturates : IRRewrite.shl_saturates := by
  intro w k a _ _ _ hk hs
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt hk]
  exact BitVec.shiftLeft_eq_zero hs

#print axioms checked_shl_saturates
"#,
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("sorryAx"), "{stdout}");
}
