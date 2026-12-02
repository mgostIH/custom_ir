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
