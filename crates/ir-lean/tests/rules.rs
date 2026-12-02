use std::{
    io::Write as _,
    process::{Command, Stdio},
};

use ir_lean::rules::obligations;

/// Opt-in: `cargo test -p ir-lean --test rules lean_elaborates -- --ignored`.
#[test]
#[ignore = "requires the locally installed Lean 4 toolchain"]
fn lean_elaborates_registry_and_checks_guarded_rewrite() {
    let mut lean = Command::new("elan")
        .args(["run", "leanprover/lean4:v4.35.0", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the local Lean toolchain");
    let result = (|| {
        let mut stdin = lean.stdin.take().expect("Lean stdin");
        stdin.write_all(obligations().expect("valid registry").as_bytes())?;
        stdin.write_all(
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
"#
            .as_bytes(),
        )
    })();
    let output = lean.wait_with_output().expect("wait for Lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "Lean rejected obligations:\n{stdout}{stderr}"
    );
    result.expect("send generated obligations and proof to Lean");
    assert!(!stdout.contains("sorryAx"), "{stdout}");
}
